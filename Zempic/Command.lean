/-
Copyright 2026 Keith Adler. Licensed under the Apache License, Version 2.0.
-/
import Lean
import Zempic.Emit
import Zempic.Config

open Lean Elab Command

/-- Allow `#zempic` on a Lean version other than the supported one, at your own risk. -/
register_option zempic.allowOtherLean : Bool := {
  defValue := false
  descr := "(leanzempic) run on a Lean version the backend was not tested with"
}

namespace Zempic

/-- `#zempic f g` prints Haskell for `f`, `g` and what they reach.
`#zempic f g to "path/Name.hs"` writes it (module name = file stem), and also writes `Name.core`. -/
syntax (name := zempicCmd) "#zempic " ident+ (" to " str)? (&" mode " ident)? : command

-- Keep generated modules next to the requested file, including for core mode.
private def checkOutput (path : String) : Except String String := do
  let fp := System.FilePath.mk path
  let name := fp.fileStem.getD ""
  let valid := match name.toList with
    | [] => false
    | c :: cs => c.isUpper && cs.all (fun x => x.isAlphanum || x == '_' || x == '\'')
  unless fp.extension == some "hs" && valid do
    throw s!"leanzempic: invalid output '{path}'. Use a capitalized Haskell module filename such as build/Out.hs"
  return name

-- Stage all files on the destination filesystem. Publish the public module
-- last, so a failed write cannot leave a new wrapper and missing imports.
private def publish (dir : System.FilePath) (files : Array (String × String)) : IO Unit := do
  IO.FS.createDirAll dir
  for (rel, _) in files do
    let dst := dir / rel
    if let some parent := dst.parent then IO.FS.createDirAll parent
    if ← dst.isDir then throw (IO.userError s!"leanzempic: expected a file at {dst}, found a directory")
  let tmp := dir / s!".zempic-{← IO.rand 0 0xFFFFFFFFFFFFFFFF}"
  IO.FS.createDir tmp
  try
    for (rel, text) in files do
      let out := tmp / rel
      if let some parent := out.parent then IO.FS.createDirAll parent
      IO.FS.writeFile out text
    for (rel, _) in files.reverse do
      IO.FS.rename (tmp / rel) (dir / rel)
  finally
    IO.FS.removeDirAll tmp

/-- Elaborate `#zempic`: emit the Haskell files and the Core dump for the named constants. -/
@[command_elab zempicCmd] def elabZempic : CommandElab := fun stx => do
  let allow := zempic.allowOtherLean.get (← getOptions)
  if let .error msg := checkLean Lean.version.major Lean.version.minor allow then throwError msg
  let ids := stx[1].getArgs
  let path? := stx[2].getArgs[1]?.map (·.isStrLit?.get!)
  let mut roots : Array Name := #[]
  for i in ids do
    let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    if roots.contains root then throwErrorAt i "leanzempic: duplicate export '{root}'"
    roots := roots.push root
  let modName ← match path? with
    | some p => match checkOutput p with
      | .ok name => pure name
      | .error msg => throwError msg
    | none => pure "Out"
  let mode := (stx[3].getArgs[1]?.map (·.getId.toString)).getD "auto"
  if let .error msg := checkMode mode then throwError msg
  if mode == "core" then
    let (stub, zc) ← liftCoreM <| emitCore modName roots
    match path? with
    | some p =>
      let fp := System.FilePath.mk p
      publish (fp.parent.getD ".") #[(modName ++ ".hs", stub), (modName ++ ".zc", zc)]
      logInfo m!"leanzempic: wrote the stub {p} and {fp.withExtension "zc"} for the Core plugin"
    | none => logInfo m!"{stub}\n{zc}"
    return
  let (files, core, fusible) ← liftCoreM <| emitFiles modName roots mode
  if fusible then
    logWarning m!"leanzempic: this code uses Lean's own list loops (map, filter, foldl, ...). Put `set_option zempic.fuse true` before the definitions and GHC can fuse them, typically 2x to 5x faster on list pipelines (README, \"List fusion\")."

  match path? with
  | some p =>
    let fp := System.FilePath.mk p
    let dir := fp.parent.getD "."
    publish dir (files.push (modName ++ ".core", core))
    logInfo m!"leanzempic: wrote {files.size} Haskell file(s) next to {p}"
  | none => logInfo m!"{"\n".intercalate (files.toList.map (·.2))}\n{core}"

end Zempic
