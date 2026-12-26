import Zempic

open Lean in
run_cmd do
  let targets := [``Zempic.mangle_injective, ``Zempic.Proofs.sliceModel_eq,
    ``Zempic.Checked.Expr.correct, ``Zempic.Checked.Expr.with_fallback,
    ``Zempic.Checked.Expr.translation, ``Zempic.Checked.shiftChunks_correct,
    ``Zempic.Own.update_preserves_live, ``Zempic.Own.all_incoming,
    ``Zempic.Own.transfer_sound, ``Zempic.Own.join_preserves_live,
    ``Zempic.Own.closure_spec, ``Zempic.Own.shared_projection,
    ``Zempic.Own.roundtrip_origin, ``Zempic.Own.invalid_projection,
    ``Zempic.Own.History.separated, ``Zempic.Own.History.frame,
    ``Zempic.Own.Uses.live, ``Zempic.Own.capture_blocks_update,
    ``Zempic.Own.later_blocks_update, ``Zempic.Execution.reverse_path,
    ``Zempic.Execution.captured_loop,
    ``Zempic.HigherOrder.simulation, ``Zempic.HigherOrder.no_stuck,
    ``Zempic.HigherOrder.divergence_iff, ``Zempic.HigherOrder.returns_iff,
    ``Zempic.HigherOrder.unguarded, ``Zempic.HigherOrder.printed,
    ``Zempic.HigherOrder.zap_spine,
    ``Zempic.HigherOrder.Bridge.accepted,
    ``Zempic.HigherOrder.Bridge.word_correct, ``Zempic.HigherOrder.Bridge.unpack_env,
    ``Zempic.HigherOrder.Bridge.auto_correct, ``Zempic.HigherOrder.Bridge.plan_correct]
  for target in targets do
    for ax in ← collectAxioms target do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{target} depends on unexpected axiom {ax}"
