"""Independent exact Bernstein replay for O7. Python standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

# Leaves 0/1/2 assert z^2 < y, H <= 0 and G >= 0, respectively.
cases=[
  (F(1,5),F(3,10),1,0,"(((((0((02)2))2)2)(((02)2)2))((22)2))"),
  (F(1,5),F(3,10),1,1,"2"),
  (F(3,10),F(14,25),F(4,5),0,"(22)"),
  (F(3,10),F(14,25),F(4,5),1,"((2((((2(02))2)2)2))2)"),
  (F(14,25),F(1),0,0,"((2(((12)(((12)1)2))2))((2((22)2))2))")]

@lru_cache(None)
def inverse(n):
    # Recover coefficients on [0,1] from values at i/n.
    rows=[]
    for i in range(n+1):
        x=F(i,n)
        rows.append([comb(n,k)*x**k*(1-x)**(n-k) for k in range(n+1)]
                    +[F(j==i) for j in range(n+1)])
    for k in range(n+1):
        pivot=rows[k][k]
        assert pivot
        rows[k]=[v/pivot for v in rows[k]]
        for j in range(n+1):
            if k!=j:
                c=rows[j][k]
                rows[j]=[a-c*b for a,b in zip(rows[j],rows[k])]
    return [r[n+1:] for r in rows]

def test_leaf(box,label,k,j):
    # H contains the term 4*k*A^2*(z^2+2*x+y). Its cubic
    # coefficient in t is 2*k*(1-s)^3/27.  Squaring H doubles the degree.
    h=(3, 3 if k else 2, 4)
    deg=[(1,1,2),h,tuple(2*r for r in h)][label]
    def value(s,t,z):
        x=t*(1-s)/4
        y=(1-s-4*x)/3
        if label==0:
            return y-z*z
        A=1+y
        target=4+2*(3+s)/(3-s)+2*k*(j-(1-2*A/(3-s)))
        left=1-x+j*k*A
        right=z*z+x
        gap=(target-(1+z)**2/A)*(z*z+2*x+y)-left-right
        scale=(3-s)*A
        return -gap*scale if label==1 else (4*left*right-gap**2)*scale**2
    grid=[range(n+1) for n in deg]
    v={}
    for idx in product(*grid):
        v[idx]=value(*(lo+(hi-lo)*i/n for (lo,hi),i,n in zip(box,idx,deg)))
    for axis,n in enumerate(deg):
        mat=inverse(n)
        def transform(idx):
            return sum(c*v[idx[:axis]+(r,)+idx[axis+1:]]
                       for r,c in enumerate(mat[idx[axis]]) if c)
        v={idx:transform(idx) for idx in v}
    # Verify the reconstructed polynomial also away from interpolation nodes.
    at=(F(2,9),F(7,13),F(3,11))
    def basis(n,i,x):return comb(n,i)*x**i*(1-x)**(n-i)
    computed=sum(b*basis(deg[0],i,at[0])*basis(deg[1],j0,at[1])*basis(deg[2],l,at[2])
                 for (i,j0,l),b in v.items())
    assert computed==value(*(lo+(hi-lo)*t for t,(lo,hi) in zip(at,box)))
    from expansion import check
    check(box,label,k,j,v)
    m=min(v.values())
    assert m>0 or (m==0 and label!=0), (box,label,m)
    return len(v)

def replay(a,b,k,j,tree):
    chars=iter(tree)
    def visit(box,depth):
        token=next(chars)
        if token.isdigit():
            return test_leaf(box,int(token),k,j)
        assert token in 'htw'
        axis='htw'.index(token)
        l,r=box[axis]
        mid=(l+r)/2
        n=0
        for segment in [(l,mid),(mid,r)]:
            n+=visit(box[:axis]+[segment]+box[axis+1:],depth+1)
        return n
    total=visit([(a,b),(F(0),F(1)),(F(1,5),F(1))],0)
    assert next(chars,None) is None
    return total

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    # Old bound for 0 < sigma <= 1/5. Test the worst endpoints.
    s=F(1,5)
    assert 4*(1-s*s)>=3+s
    assert F(9,8)**2<=F(19,15)
    assert F(11,15)/(2*(1+F(9,8))**2)<=(1-s)/(9+3*s)
    # Small z: Q/v >= 2(1+s)/(1-s+5z^2).
    assert 4*s >= (15+5*s)/25
    assert F(4,15)+F(1,25)<F(1,2)
    total=0
    trees=["wtwt0w0222w22","2","w22","twwtw022222","wwh2whw12122w2w22"]
    for (a,b,k,j,_),tree,count in zip(cases,trees,[2229,441,882,2217,2325],strict=True):
        n=replay(a,b,k,j,tree)
        assert n==count
        total+=n
        print("PASS",a,b,k,j,n)
    assert total==8094
    print("PASS",total,"coefficients agree by interpolation and direct expansion")
