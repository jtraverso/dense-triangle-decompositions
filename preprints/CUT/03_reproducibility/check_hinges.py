"""Check both hinge models and the full signed-slot construction on 3-, 6-, 9- and 12-cycles."""
from collections import Counter, defaultdict
from itertools import combinations, count, product
from random import Random
from check_octa import faces, pairs, partition


def hinge(a,b,c,x,free,kind):
    u,v,w,z = [next(free) for _ in range(4)]
    if kind == 0:
        p = faces((c,a,u),(x,u,v),(c,v,w),(x,w,z),(c,z,b))
        q = faces((x,a,u),(c,u,v),(x,v,w),(c,w,z),(x,z,b))
    else:
        if kind == 2:
            a,b = b,a
        p = faces((u,a,c),(b,c,v),(u,v,w),(b,w,z),(u,z,x))
        q = faces((u,c,v),(b,v,w),(u,w,z),(b,z,x),(u,x,a))
    left = pairs((a,b,c)) - pairs((a,b))
    right = pairs((a,b,x)) - pairs((a,b))
    assert left <= partition(p)
    h = partition(p) - left
    assert len(h) == 13 and partition(q) == h | right
    assert not h & (left | right | pairs((a,b)) | pairs((c,x)))
    assert all(set(f) & {u,v,w,z} for f in p | q)
    return p,q,h


def test(n,occurrences,kind,slot_kind,rng=None):
    # All original vertices are protected. Every triangle on them is forbidden.
    free = count(n)
    slots = defaultdict(lambda: [[], []])
    original = set(range(n))
    private = set()
    answer = [[],[]]
    permitted = set()

    def add(edges):
        assert not private & edges
        assert all(not set(e) <= original for e in edges)
        private.update(edges)

    for sign,(a,b,c) in occurrences:
        x = next(free)
        p,q,h = hinge(a,b,c,x,free,kind if rng is None else rng.randrange(3))
        permitted.update(p | q | faces((a,b,x)))
        links = [tuple(sorted((a,b))),tuple(sorted((b,c))),tuple(sorted((a,c)))]
        apex = [x] + [next(t for t in f if t not in e) for e in links[1:]
                      for f in p if set(e) <= set(f)]
        assert len(set(apex)) == len(apex) == 3 and not original & set(apex)
        core = {f for f in p if len(set(f) & original) <= 1}
        add(partition(q))
        assert len(core) == 3
        answer[sign < 0].extend(q)
        answer[sign > 0].extend(core)
        for e,y in zip(links,apex):
            slots[e][sign < 0].append(y)
    cycle = {tuple(sorted((i,(i+1)%n))) for i in range(n)}
    unmatched = set()
    for (a,b),(positive,negative) in slots.items():
        assert len(positive)-len(negative) == int((a,b) in cycle)
        for x,y in zip(positive,negative):
            p,q,h = hinge(a,b,x,y,free,slot_kind if rng is None else rng.randrange(3))
            permitted.update(p | q)
            add(h)
            answer[0].extend(q)
            answer[1].extend(p)
        if len(positive)>len(negative):
            unmatched.add((a,b))
            answer[1].extend(faces((a,b,positive[-1])))
    assert unmatched == cycle and len(private) == 15*len(occurrences)+13*sum(s<0 for s,_ in occurrences)*3
    assert partition(answer[0]) == private
    assert partition(answer[1]) == private | cycle
    assert all(f in permitted and not set(f) <= original and len(pairs(f)&cycle) <= 1
               for mode in answer for f in mode)
    return len(private),len(answer[0]),len(answer[1])


def certificate(n):
    # Find a signed representation using a fixed hub on the cycle.
    r = Counter({tuple(sorted((i,(i+1)%n))):1 for i in range(n)})
    coeff = Counter()
    def apply(t,k):
        coeff[tuple(sorted(t))] += k
        for e in pairs(t):
            r[e] -= k
    for i in range(1,n-1):
        apply((0,i,i+1),1)
    # Only double edges at hub 0 remain. Use 2[0i]-2[01] =
    # [0ij]+[0ik]-[ijk]-[0jk] minus the analogous expression for 01.
    for i in range(2,n-1):
        j,k = [v for v in range(2,n) if v != i][:2]
        for v,sgn in ((i,-1),(1,1)):
            apply((0,v,j),sgn)
            apply((0,v,k),sgn)
            apply((v,j,k),-sgn)
            apply((0,j,k),-sgn)
    # The residue -2(n-3)[01] is a multiple of 6[01]. K5 realizes the latter.
    for t in combinations(range(5),3):
        apply(t,-((n-3)//3) * (2,-1,2)[len(set(t) & {0,1})])
    assert not any(r.values())
    return [(1 if k>0 else -1,t) for t,k in coeff.items() for _ in range(abs(k))]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the checks enabled.")
    for n in (3,6,9,12):
        occ = [(1,(0,1,2))] if n == 3 else certificate(n)
        for i,j in product(range(3),repeat=2):
            sizes = test(n,occ,i,j)
        rng = Random(n)
        for _ in range(24):
            # Include a cancelling pair and vary which edge is closed by abx.
            seq = occ + [(1,(0,1,2)),(-1,(0,1,2))]
            rng.shuffle(seq)
            test(n,[(s,tuple(rng.sample(t,3))) for s,t in seq],None,None,rng)
        print(f"OK: {n}-cycle, {len(occ)} signed occurrences, 9 fixed and 24 mixed hinge combinations, private/off/on = {sizes}")
