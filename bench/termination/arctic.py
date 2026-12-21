"""Five-dimensional max-plus proposals. Entries encode -infinity as 0."""
from itertools import chain

# Reindexed and shifted from Emre Yolcu's published relative proof
# https://github.com/emreyolcu/rewriting-collatz/blob/main/proofs/farkas.log
def proposal():
    rows = [
        ["....00","......","......","......","......"], # d
        [".....1","......","......","......","......"], # c
        ["....00","......","1.2...","......","...2.."], # a
        ["2....0","......","..2...","......",".4...1"], # b
        ["2.3...","......","3.4...","1.3..0","2.4..."], # e
        ["0.3...","0.2...","3.4...","....00","....11"], # f
        ["1.....","0.....","3.4...","......","2....."], # g
    ]
    digits = (str(0 if v=="." else int(v)+1) for row in chain(*rows) for v in row)
    return ("J "+",".join(digits)+";F"+" 0,0,0,0,0,1"*2+
            " 0,0,1,0,0,1"*2+" 2,0,3,0,0,1"*3)


def remove(rs, token):
    entries = list(map(int, token.split(",")))
    def form(w):
        m = [[int(i==j) for j in range(6)] for i in range(6)]
        for a in reversed(w):
            rows = [entries[30*a+6*i:30*a+6*i+6] for i in range(5)]
            m = [[max([0]+[x+y-1 for x,y in zip(row,col) if x and y])
                  for col in zip(*m)] for row in rows]+[m[-1]]
        return m
    remaining = []
    for left,right in rs:
        l,r = left[::-1],right[::-1]
        x,y = form(l),form(r)
        if any(a<b for a,b in zip(chain(*x),chain(*y))):
            return None
        if 0 not in l+r:
            remaining.append((l,r))
        elif not (l[:1]==r[:1]==(0,) and 0 not in l[1:]+r[1:] and x[0][-1]
                  and all(a>b or not b for a,b in zip(x[0],y[0]))):
            return None
    return remaining
