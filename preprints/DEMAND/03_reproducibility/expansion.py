"""Exact independent polynomial expansion for Paper D, Table 1.
All operations are on sparse polynomials over Q, before interpolation.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

class Poly(dict):
    def __init__(self,n):
        super().__init__(n if isinstance(n,dict) else {(0,0,0):F(n)})
    def __add__(self,other):
        c=self.copy()
        for a,v in Poly(other).items():
            c[a]=c.get(a,0)+v
        return Poly({a:v for a,v in c.items() if v})
    __radd__=__add__
    def __mul__(self,other):
        c={}
        for a,v in self.items():
            for b,w in Poly(other).items():
                p=tuple(x+y for x,y in zip(a,b))
                c[p]=c.get(p,0)+v*w
        return Poly({a:v for a,v in c.items() if v})
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __sub__(self,other):return self+(-other)
    def __rsub__(self,other):return -self+other
    def square(self):return self*self
    def degree(self):return tuple(max(a[i] for a in self) for i in range(3))

def polynomial(box,label,k,j):
    s,t,z=[lo+(hi-lo)*Poly({tuple(int(h==i) for h in range(3)):F(1)})
           for i,(lo,hi) in enumerate(box)]
    x=(1-s)*t*F(1,4)
    y=(1-s)*(1-t)*F(1,3)
    if label==0:return y-z.square()
    A=1+y
    B=3-s
    f=1-x+j*k*A
    g=z.square()+x
    N=4*B+2*(3+s)+2*k*(j*B-4*x-y)
    H=(z.square()+2*x+y)*(N*A-B*(1+z).square())-B*A*(f+g)
    G=4*(B*A).square()*f*g-H.square()
    assert H.degree()==(3,3 if k else 2,4),H.degree()
    assert G.degree()==(6,6 if k else 4,8),G.degree()
    return -H if label==1 else G

def bernstein(P):
    deg=P.degree()
    values=P
    for axis,n in enumerate(deg):
        ans={}
        for a,value in values.items():
            r=a[axis]
            for i in range(r,n+1):
                b=a[:axis]+(i,)+a[axis+1:]
                ans[b]=ans.get(b,0)+value*F(comb(i,r),comb(n,r))
        values=ans
    return {a:values.get(a,0) for a in product(*(range(d+1) for d in deg))}

def check(box,label,k,j,interpolated):
    v=bernstein(polynomial(box,label,k,j))
    assert v==interpolated,(box,label,k,j)
    assert min(v.values())>=0 and (label!=0 or min(v.values())>0)
