"""Match Table 1 against the saved Certo Math payloads and Lean tests."""
import re,json
from pathlib import Path
from fractions import Fraction as F
from replay25 import cases
from expansion import polynomial
home=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Use Python without -O')
source=(home.parent/'05_formalization/lean/Global.lean').read_text('utf8')
tests=re.findall(r'Poly\.test ((?:\d+ ){8})(true|false) \) = true := by decide \+kernel',source)
trees=["wtwt0w0222w22","2","w22","twwtw022222","wwh2whw12122w2w22"]
def split(tokens,box):
    t=next(tokens)
    if t.isdigit():
        yield box,int(t)
        return
    i='htw'.index(t)
    l,h=box[i]
    mid=(l+h)/2
    for sub in [(l,mid),(mid,h)]:
        yield from split(tokens,box[:i]+[sub]+box[i+1:])
n=0
for (a,b,k,j,_),tree in zip(cases,trees,strict=True):
    it=iter(tree)
    for box,digit in split(it,[(a,b),(F(0),F(1)),(F(1,5),F(1))]):
        spec=json.loads((home/'signs'/f'{n:02}.json').read_text(encoding='utf8'))
        assert spec['provenance']['certo_version']=='0.41.0'
        payload=spec['payload']
        assert payload['holds'] and [tuple(map(F,payload['box'][h])) for h in 'stz']==box
        p=polynomial([(F(0),F(1))]*3,digit,k,j)
        if not digit:p=p-F(1,10000)
        assert p=={tuple(map(int,r.split())):F(v) for r,v in payload['poly'].items() if F(v)}
        if digit:
            coords=[str(v*s) for ends,s in zip(box,[1200,120,400]) for v in ends]
            expected=' '.join(coords+[str(5*k),str(j)])+' '
            tests.remove((expected,'true' if digit==2 else 'false'))
        n+=1
    assert next(it,None) is None
assert not tests and n==25
print('PASS 25 Certo polynomials and domains, 22 Lean kernel-test inputs, 3 excluded domains')
