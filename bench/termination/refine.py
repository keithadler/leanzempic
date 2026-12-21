"""Refine context-extended loop searches, retaining one witness per system."""
import subprocess
import time


def refine(out, cap, weight, lines, existing):
    data="".join((s if old=="-" else "")+"\n" for s,old in zip(lines,existing,strict=True))
    start=time.perf_counter()
    results=subprocess.check_output([out/"priority",str(cap),str(weight)],input=data,text=True).splitlines()
    print("priority",cap,weight,sum(r!="-" for r in results),round(time.perf_counter()-start,2),flush=True)
    return [r if r!="-" else old for old,r in zip(existing,results,strict=True)]
