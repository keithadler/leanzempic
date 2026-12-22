"""Run the new searches on the complement of the 410-system baseline."""
import subprocess
from collections import Counter
import time
from plans import replay
from automata import verify
import block
import dual
from tpdb import DB

TARGET = {"Gebhardt_06","Secret_05_SRS","Secret_06_SRS","Waldmann_06_SRS",
          "Waldmann_07_size11","Waldmann_07_size12","Waldmann_23","Wenzel_16","Yolcu_21"}


def word(w):
    return ",".join(map(str,w))


def expand(rs,line):
    # Decode the proposal into explicit contexts. A successful check
    # independently recomputes both endpoints of every step.
    if line == "-":
        return "-"
    seed,offset,*steps = line.split()
    start = tuple(ord(c)-97 for c in seed)
    current = start
    trace = []
    for token in steps:
        i,pos = map(int,token.split(","))
        l,r = rs[i]
        if not (0<=i<len(rs) and 0<=pos<=len(current)) or current[pos:pos+len(l)]!=l:
            raise ValueError("redex mismatch")
        left,right = current[:pos],current[pos+len(l):]
        trace.append("/".join(map(word,(left,l,r,right))))
        current = left+r+right
    k = int(offset)
    if k<0 or current[k:k+len(start)]!=start or not trace:
        raise ValueError("loop does not close")
    return ";".join([word(start),word(current[:k]),word(current[k+len(start):]),*trace])


def parse(s):
    return tuple(map(int,s.split(","))) if s else ()


def loop_ok(rs,trace):
    if trace=="-":
        return False
    start,left,right,*steps=trace.split(";")
    current=parse(start)
    for step in steps:
        p,l,r,s=map(parse,step.split("/"))
        if current!=p+l+s or (l,r) not in rs:
            return False
        current=p+r+s
    return bool(steps) and current==parse(left)+parse(start)+parse(right)


def discover(out,systems,prior):
    from automata import solve
    paths=sorted((DB/"SRS_Standard").rglob("*.xml"))
    rows=(out/"systems.txt").read_text().splitlines()
    def search(name,cmd,mask):
        start=time.perf_counter()
        data="".join((line if take else "")+"\n" for line,take in zip(rows,mask,strict=True))
        output=subprocess.check_output([out/cmd[0],*cmd[1:]],input=data,text=True)
        (out/name).write_text(output)
        print(name,round(time.perf_counter()-start,3),"seconds",flush=True)
    for target,file in [(True,"nine3.raw"),(False,"other3.raw")]:
        search(file,["tune3","deep","focus"],
               [not p and (path.parent.name in TARGET)==target for p,path in zip(prior,paths,strict=True)])
    search("loops2.raw",["loops","150000"],[not p for p in prior])
    with (out/"state.raw").open("w") as f:
        for rs,old in zip(systems,prior,strict=True):
            print((solve(rs) if not old else None) or "-",file=f)
    from automata import prefixes
    from refine import refine
    def load(name):
        return (out/name).read_text().splitlines()
    groups=[p.parent.name for p in paths]
    binary=[g in {"Gebhardt_06","Waldmann_23"} for g in groups]
    search("binary25.raw",["cycles","25"],binary)
    with (out/"bigger.raw").open("w") as f:
        for j,(rs,use) in enumerate(zip(systems,binary)):
            if groups[j]=="Wenzel_16" and not prior[j]:
                n=1+max(x for pair in rs for w in pair for x in w)
                for rev in (False,True):
                    oriented=[(l[::-1],r[::-1]) for l,r in rs] if rev else rs
                    cert=prefixes(oriented,n,1,rev,factors=True)
                    if cert:
                        print(j,cert,file=f)
                        break
                continue
            if not use:
                continue
            for k in [5,6]:
                for b in [1,2,3]:
                    for rev in [False,True]:
                        rules=[(l[::-1],r[::-1]) for l,r in rs] if rev else rs
                        cert=prefixes(rules,2,b,rev,k)
                        if cert:
                            break
                    if cert:
                        break
                if cert:
                    break
            if cert:
                print(j,cert,file=f)
    lines=[row if fam in TARGET and not old and st==loop=="-" else ""
           for row,fam,old,st,loop in zip(rows,groups,prior,load("state.raw"),load("loops2.raw"),strict=True)]
    subset=[line if fam not in {"Wenzel_16","Yolcu_21"} else "" for line,fam in zip(lines,groups)]
    results=refine(out,90000,4,subset,["-"]*len(lines))
    for cap,weight in [(110000,14),(145000,1)]:
        results=refine(out,cap,weight,lines,results)
    (out/"refined.raw").write_text("\n".join(results)+"\n")
    assemble(out,systems,prior)


def assemble(out,systems,prior):
    def load(name):
        return (out/name).read_text().splitlines()
    methods=[]
    proposals=[]
    traces=[]
    states=load("state.raw")
    for item in load("bigger.raw"):
        j,p=item.split(" ",1)
        states[int(j)]=p
    loops=[next((r for r in options if r!="-"),"-") for options in
           zip(load("loops2.raw"),load("refined.raw"),load("binary25.raw"),strict=True)]
    for rs,state,nine,other,loop in zip(systems,states,load("nine3.raw"),
                                       load("other3.raw"),loops,strict=True):
        label="unknown"
        # Include a real rejected proposal for systems without a new witness.
        candidate="S 1 1 1 0 0 0"
        if state!="-" and verify(rs,state):
            candidate,label=state,"automaton"
        else:
            for row in (nine,other):
                if row!="-" and replay(rs,row):
                    candidate,label=row,"matrix"
                    break
        if label=="unknown" and loop=="-":
            from arctic import proposal
            if any(l[-1:]==(0,) for l,r in rs) and all(
                    len(w)<=4 and max(w,default=0)<7 for pair in rs for w in pair):
                if replay(rs,proposal()):
                    candidate,label=proposal(),"arctic"
        if label=="unknown" and loop=="-" and not prior[len(methods)]:
            cert=block.solve(rs)
            if cert:
                candidate,label=cert,"block"
        trace=expand(rs,loop)
        if trace!="-":
            if label!="unknown" or not loop_ok(rs,trace):
                raise ValueError("invalid or contradictory loop")
            label="loop"
        methods.append(label)
        proposals.append(candidate)
        traces.append(trace)
    from morph import refine as refine_affine
    paths=sorted((DB/"SRS_Standard").rglob("*.xml"))
    pending={i:rs for i,(rs,path) in enumerate(zip(systems,paths,strict=True))
             if path.parent.name=="Wenzel_16" and not prior[i] and methods[i]=="unknown"
             and len(rs)==1 and all(0<len(w)<=15 and max(w)<=2 for w in rs[0])}
    refine_affine(out,pending,methods,proposals)
    from contextual import cascade
    cascade(out,systems,prior,methods,proposals)
    from supplement import refine as supplement
    supplement(out, systems, prior, methods, proposals, traces, [p.parent.name for p in paths], load("systems.txt"))
    for name,data in (("target",proposals),("loop",traces),("target_sources",methods)):
        (out/(name+".txt")).write_text("\n".join(data)+"\n")
    print(Counter(methods),flush=True)


def validate(path,systems,loop):
    out=[]
    for rs,line in zip(systems,path.read_text().splitlines(),strict=True):
        if loop:
            ok=loop_ok(rs,line)
        elif line.startswith("D "):
            ok=dual.verify(rs,line)
        elif line.startswith(("U ","V ")):
            ok=block.verify(rs,line)
        elif line.startswith(("S ","T ")):
            ok=verify(rs,line)
        else:
            ok=replay(rs,line)
        out.append(int(ok))
    return out
