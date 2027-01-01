"""Integer checks of the example, independent of the existential constants."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm
for i in range(1,100):
    x=Fraction(i,10000)
    a,b=Fraction(1,4)+x,Fraction(3,16)-x/4
    n=6*lcm(16,a.denominator,b.denominator)
    A,B=int(n*a),int(n*b)
    d=n//16
    groups=[A,d,B-d,d,B-d,B,B]
    part=[0,1,1,2,2,3,4]
    assert sum(groups)==n and all(z>0 and z%6==0 for z in groups)
    for changed in (False,True):
        edges=[(u,v) for u,v in combinations(range(7),2) if part[u]!=part[v] and not(changed and (u,v)==(1,3))]
        neighbors=[{v for v in range(7) if tuple(sorted((u,v))) in edges} for u in range(7)]
        degrees=[sum(groups[v] for v in row) for row in neighbors]
        common={(u,v):sum(groups[w] for w in neighbors[u]&neighbors[v]) for u,v in edges}
        assert all(z%2==0 for z in degrees)
        assert sum(groups[u]*groups[v] for u,v in edges)%3==0
        assert min(degrees)==n-A
        assert 4*max(sum(groups[u]*groups[v] for u,v in edges if side[u]!=side[v]) for side in product([0,1],repeat=7)) < Fraction(99,100)*n*n
        if not changed:
            assert min(3*(k-Fraction(n,100))-2*max(degrees[u],degrees[v]) for (u,v),k in common.items())>0
        else:
            assert degrees[1]==n-B-d and common[0,1]==3*B-d
            assert 3*common[0,1]-2*degrees[1]==-11*x*n/4<0
print('PASS for 99 rational choices, both graphs, all group cuts and local tests')
