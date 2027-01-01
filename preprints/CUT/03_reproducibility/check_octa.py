"""Finite checks for the switching and the two test families in RUTA.md."""
from collections import Counter
from itertools import combinations, product


def pairs(t):
    return set(combinations(sorted(t), 2))


def faces(*triples):
    return {tuple(sorted(t)) for t in triples}


def modes(a, b, c, x, y, z):
    return (faces((x,y,c), (x,b,z), (a,y,z)),
            faces((x,b,c), (a,y,c), (a,b,z), (x,y,z)))


def partition(ts):
    counts = Counter(e for t in ts for e in pairs(t))
    assert all(d == 1 for d in counts.values())
    return set(counts)


def local_check():
    off, on = modes(*range(6))
    root = pairs(range(3))
    private = partition(off)
    assert len(private) == 9 and not private & root
    assert partition(on) == private | root
    assert not off & on and all(len(pairs(t) & root) <= 1 for t in off | on)
    assert [sum(max(e) == i for e in private) for i in range(3, 6)] == [2, 3, 4]
    assert [sum(max(t) == i for t in off | on) for i in range(3, 6)] == [1, 2, 4]


def joint_check():
    # Three reservoirs share one vertex. Forbid all 21 original catalogue faces.
    original = [modes(0, i, i+1, i+2, i+3, i+4) for i in (1, 6, 11)]
    roots = [pairs((0, i, i+1)) for i in (1, 6, 11)]
    reserve = set.union(*roots)
    base = set.union(*(partition(off) for off, _ in original))
    forbidden = set.union(*(off | on for off, on in original))
    occupied = base | reserve
    n = 84
    # Missing edges form a star-free matching outside the original vertices.
    missing = {(i, i+1) for i in range(16, n, 2)}
    helpers = Counter()
    installed = {}
    for t in sorted(forbidden):
        a, b, c = t
        chosen = []
        for step in range(3):
            for v in range(n):
                if v in t or v in chosen or helpers[v] >= 3:
                    continue
                trial = chosen + [v] + [-1] * (2-step)
                now = {f for f in set.union(*modes(a,b,c,*trial)) if v in f and -1 not in f}
                new = {e for f in now for e in pairs(f) if v in e}
                if new & (occupied | missing) or now & forbidden:
                    continue
                chosen.append(v)
                helpers[v] += 1
                break
            else:
                raise AssertionError((t, step))
        off, on = modes(*t, *chosen)
        private = partition(off)
        assert not private & (occupied | missing)
        assert partition(on) == private | pairs(t)
        assert not (off | on) & forbidden
        installed[t] = off, on
        occupied |= private
    catalog = set.union(*(off | on for off, on in installed.values()))
    assert len(catalog) == 7 * len(forbidden)
    assert max(Counter(e for f in catalog for e in pairs(f)).values()) <= 2
    assert all(len(pairs(t) & reserve) <= 1 for t in catalog)
    selectors = []
    for bits in product((0, 1), repeat=3):
        selected = set.union(*(p[b] for p, b in zip(original, bits)))
        residual = set().union(*(r for r, b in zip(roots, bits) if b))
        assert partition(selected) == base | residual
        answer = set.union(*(p[t in selected] for t, p in installed.items()))
        assert partition(answer) == (occupied - reserve) | residual
        selectors.append((selected, answer))
    for (s, a), (t, b) in combinations(selectors, 2):
        assert len(a ^ b) == 7 * len(s ^ t)
    print(f"OK: {len(forbidden)} forbidden, {len(catalog)} permitted, {len(selectors)} responses, 28 comparisons")


def families():
    patterns = {(0,0,0), (0,1,1), (0,2,2), (0,3,3), (1,2,3)}
    def weight(i, j):
        if i == j:
            return 2 if i == 0 else 0
        return -1 if 0 in (i, j) else 2
    for t in product(range(4), repeat=3):
        if tuple(sorted(t)) not in patterns:
            assert sum(weight(i, j) for i, j in combinations(t, 2)) % 4 == 0
    for u in range(1, 101):
        n = 24*u + 3
        sizes = [6*u] + [6*u+1]*3
        total = sum(weight(i,j)*sizes[i]*sizes[j] for i,j in combinations(range(4),2))
        total += sum(weight(i,i)*s*(s-1)//2 for i,s in enumerate(sizes))
        assert total % 4 == 2 and n*(n-1)//2 % 3 == 0 and n % 2
        for i,j in product(range(4), repeat=2):
            lost = sum(sizes[k] - (i == k) - (j == k) for k in range(4)
                       if tuple(sorted((i,j,k))) in patterns)
            assert lost <= 6*u+1 and 4 + 3*lost < n
        if u < 4:
            continue
        n, independent = 30*u+3, 6*u+3
        blocked = 3*n//20
        assert (n*(n-1) - independent*(independent-1)) % 6 == 0
        assert (n-independent) % 2 == (n-1) % 2 == 0
        assert 100*max(independent, 1+blocked-2) <= 22*n
        assert 4*independent+3*(blocked-2) > n
    print("OK: 100 parity obstructions and 97 divisible local examples")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the checks enabled.")
    local_check()
    joint_check()
    families()
