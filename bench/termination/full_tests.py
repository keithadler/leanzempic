"""Small, hand-labeled fixtures, independent of the TPDB download."""
import tempfile
from pathlib import Path
from plans import replay
from full import ENGINES, encode, run, validate, write_cases

ZERO = (0, 0, 0, 0, 0, 0)
A = (0,)
B = (1,)
C = (2,)


def test(path, method, row, cases):
    rules, labels = zip(*cases)
    file = path / "cases"
    table = path / "table"
    write_cases(file, rules)
    table.write_text(" ".join(map(encode, row)) + "\n")
    if validate(method, rules, [row]) != list(labels):
        raise ValueError("Reference disagrees with fixture")
    for engine in ENGINES:
        run(engine, file, table, method, labels)


def main(path):
    # f_a(x)=2x, f_b(x)=x+1. Swapping ab to ba decreases the constant.
    test(path, "polynomial", [(1,0,0,0,0,0), (0,0,1,0,0,0)], [
        ([(A+B, B+A)], 1), ([(B+A, A+B)], 0), ([(A,A)], 0),
        ([((),B)], 0), ([(B,())], 1), ([(B,A)], 0)])
    # The x += y shear sees the effect of y += 1 only on the right.
    test(path, "matrix", [(0,1,0,0,0,0), (0,0,0,1,0,0), (0,0,5,0,0,0)], [
        ([(A+B, B+A)], 1), ([(B+A, A+B)], 0), ([(C,B)], 0)])
    # Constructors do not produce pairs. A defined head under a constructor does.
    test(path, "dp", [(0,0,0,0,0,2), (0,0,0,0,0,1), ZERO], [
        ([(A,C+B),(B,C)], 1), ([(A,C+A)], 0), ([(A,B),(B,A)], 0),
        ([(A,C+C+C)], 1), ([(A,())], 1), ([(A,C+B),(B,A)], 0)])
    test(path, "dp", [ZERO, (0,0,1,0,0,0)], [([(A,B)], 0)])
    test(path, "additive", [ZERO]*25 + [(0,0,2**100,0,0,0)],
         [([((25,), A)], 1), ([(A,(25,))], 0)])
    # Equal weights require a strict marked decrease at every defined head.
    big = 2**100
    test(path, "dp", [(0,0,big,0,2,1), (0,0,big,0,2,0), ZERO], [
        ([(A+B,C+B+B),(B,())], 1), ([(A+B,C+A+B)], 0),
        ([(A+B,B+A),(B,())], 1), ([(A,B+B)], 0)])
    # abc-style elimination: first remove a → bb by counting a, then b → ε.
    first = "F 0,0,1,0,0,1 0,0,0,0,0,1"
    second = "F 0,0,0,0,0,1 0,0,1,0,0,1"
    shear = "0,1,0,0,0,1 0,0,0,1,0,1"
    pair = [(A,B+B),(B,())]
    fixtures = [
        (pair, first+";"+second, 1),
        (pair, first, 0),
        (pair, second+";"+first, 0),
        (pair, "-", 0),
        ([(B+A,A+B)], "R "+shear, 1),
        ([(B+A,A+B)], "F "+shear, 0),
        ([(A+B,B+A),(B+A,A+B)], "R "+shear, 0),
        ([(A,A)], first+";"+second, 0),
        ([(A,B)], "F 0,0,1,0,0,0 0,0,0,0,1,0", 0),
        ([(A,())], f"F 0,0,{2**100},0,1,1", 1)]
    # A 3D shear detects whether z was translated before x += z.
    cube = "0,0,1,0,0,1,0,0,0,0,1,0 0,0,0,0,0,1,0,0,0,0,1,1"
    from guided import components, graph
    if components({0:{1},1:{0,2},2:set()}) != {0:0,1:0,2:2}:
        raise ValueError("SCC partition")
    # Two mutually recursive heads and an edge to a lower component.
    recursive = [(A+C,B), (B+C,A), (A,B+C)]
    dag = [(A+C,B),(B+C,A),(B,C)]
    cert = graph(dag,3)
    if not cert or graph(recursive,3) is not None:
        raise ValueError("SCC synthesis")
    fixtures += [
        ([(A+B,B+A)], "C "+cube, 1),
        ([(A+B,B+A)], "B "+cube, 0),
        ([(B+A,A+B)], "B "+cube, 1),
        ([(A,B)], "C 0,0,0,1,0,1,0,0,0,0,0,0 0,0,0,0,0,1,0,0,0,0,1,0", 0),
        ([(A,())], f"C 0,0,0,{2**100},0,1,0,0,0,0,1,0", 1),
        (dag, "G "+cert, 1),
        ([(l[::-1],r[::-1]) for l,r in dag], "H "+cert, 1),
        (recursive, "G "+cert, 0),
        ([(A,B),(B,A)], "G "+cert, 0)]
    write_cases(path/"cases", [rs for rs, _, _ in fixtures])
    (path/"plans").write_text("".join(plan+"\n" for _, plan, _ in fixtures))
    answers = [ok for _, _, ok in fixtures]
    if [replay(rs, plan) for rs, plan, _ in fixtures] != answers:
        raise ValueError("Plan oracle disagrees with fixture")
    for engine in ENGINES:
        run(engine, path/"cases", path/"plans", "plan", answers)
    from targeted import validate
    # With a multiplier of two the last position counts twice as much.
    scalar = "S 1 2 2 0,0 1,2 0"
    # A changes the state. Evaluating the bare redex is not enough when
    # some suffix can cost more after a rewrite.
    unsafe = "S 2 2 1 0,1,0,1 2,1,9,0 0,0,0,0"
    from supplement import compact, mirror, synthesize
    redundant = "S 2 2 2 0,1,1,0 1,2,1,2 0,0,0,0"
    if compact([(A+B,B+A)], redundant) != scalar:
        raise ValueError("Equivalent states did not merge")
    # Costs and transitions must accommodate both the growing and shrinking rules.
    mixed = [(A+B+B,A), (A+A,B+B+B), (B+B+A,A+B+A)]
    machine = synthesize(mixed, 2, 2, False)
    if not machine or synthesize([(A,A)], 2, 1, False):
        raise ValueError("Unexpected automaton synthesis result")
    from dual import block_machine
    dual = block_machine((0,1,2))
    simple = (A+B+C+B, B+C+B+B+(A+B+C)*2)
    missing_bonus = dual.rsplit(" ", 1)[0] + " " + ",".join(["0"]*12)
    scores = [
        ([simple], dual, 1),
        ([simple, (A+B+C+B, B+C+B+B+(A+B+C)*5)], dual, 1),
        ([simple[::-1]], dual, 0),
        ([simple], missing_bonus, 0),
        ([simple, (B,B)], dual, 0),
        ([(A,A+A)], dual, 0),
        (mixed, machine, 1),
        ([(A,A)], machine, 0),
        ([(A+B,B+A)], scalar, 1),
        ([(B+A,A+B)], scalar, 0),
        ([(B+A,A+B)], "T"+scalar[1:], 1),
        ([(B,A+A)], "S 1 2 2 0,0 0,100 0", 0),
        ([(A,B)], unsafe, 0),
        ([(A,A)], scalar, 0),
        ([(A,B)], f"S 1 2 1 0,0 {2**100},0 0", 1)]
    # Group pairs of A from the right. Every pair triples the weight of
    # subsequent B symbols. Test direction, equality and continuation safety.
    blocks = "V 2 2 1,0,0,0 0,1,0,1 0,0,2,0"
    pair = (A+B+A+A,A+A+A+B+A+B)
    scores.extend([
        ([pair],blocks,1),
        ([pair],"U"+blocks[1:],0),
        ([pair[::-1]],blocks,0),
        ([pair],blocks[:-3]+"1,0",0),
        ([(A,B)],"U 2 2 1,0,1,0 1,0,1,0 0,0,0,0",0),
        ([(A,B)],"U 1 2 0,0 1,0 0,1",0),
        ([(A,B)],"U 2 2 0,0,0,0 1,0,0,1 0,0,0,0",0),
        ([(A,B)],f"U 1 2 0,0 {2**100},0 {2**100},0",1)])
    # Composing the seed edge x -> 1 + 3x twice must give 4 + 9x.
    from morph import transforms, transfer
    from full import OUT
    seed = "U 1 2 0,0 1,0 2,0"
    if ((0,4,9),) not in transforms(seed,2):
        raise ValueError("bad affine composition")
    lifted = transfer({0:[pair]},[blocks],OUT,binary=1)
    if 0 not in lifted:
        raise ValueError("substitution lost the identity mapping")
    scores.extend([([pair],lifted[0],1),([pair[::-1]],lifted[0],0)])
    # Compile the two-state substitution into a product table and test
    # it without consulting the search machinery during replay.
    import contextual
    product = contextual.find({0:[pair],1:[(A,A)]}, [blocks], OUT/"parser", 2, 2, 1)
    if set(product)!={0}:
        raise ValueError("contextual proposal disagrees with fixtures")
    scores.extend([([pair],product[0],1), ([pair[::-1]],product[0],0),
                   ([(A,A)],product[0],0)])
    # The transient state leads to a two-state sink. Renumbering must
    # preserve both letter columns and update every destination.
    padded = "V 3 2 1,2,2,1,1,1 0,1,0,1,0,1 0,0,0,0,2,0"
    small = contextual.compact(padded)
    if small != blocks:
        raise ValueError("unexpected reachable state table")
    scores.extend([([pair],small,1), ([pair[::-1]],small,0)])
    from arctic import proposal
    arc = proposal()
    marked = ((5,0), A)
    plain = ((2,4),(4,2))
    scores.extend([
        ([marked,plain],arc,1),
        ([marked,plain],arc.split(";")[0],0),
        ([marked],arc.split(";")[0],1),
        ([(A,A)],arc,0),
        ([((0,5,0),A)],arc,0),
        ([marked],"J 0",0),
        ([marked[::-1]],arc,0)])
    cycle = [(A,B),(B,A)]
    trace = "0,1;2;;/0,1/2,0,1/"
    if mirror(mirror(trace)) != trace:
        raise ValueError("Trace reversal must be an involution")
    loops = [
        ([(B+A,B+A+C)], mirror(trace), 1),
        ([(B+A,C+B+A)], mirror(trace), 0),
        (cycle, "0;;;/0/1/;/1/0/", 1),
        (cycle, "0;;;/0/1/", 0),
        (cycle, "0;;", 0),
        (cycle, "0;;;/0/0/", 0),
        (cycle, "0;;;/0/1/;1/1/0/", 0),
        ([(A,B+A)], "0;1;;/0/1,0/", 1),
        ([(A,B+A)], "0;;1;/0/1,0/", 0),
        ([(A,A)], "0;;;/0/0/", 1)]
    for method,cases in [("target",scores),("loop",loops)]:
        write_cases(path/"cases", [rs for rs,_,_ in cases])
        (path/"props").write_text("".join(p+"\n" for _,p,_ in cases))
        answers = [v for _,_,v in cases]
        if validate(path/"props",[rs for rs,_,_ in cases],method=="loop")!=answers:
            raise ValueError("New oracle disagrees with fixture")
        for engine in ENGINES:
            run(engine,path/"cases",path/"props",method,answers)
    print("88 hand-labeled checks passed for every implementation and oracle")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
