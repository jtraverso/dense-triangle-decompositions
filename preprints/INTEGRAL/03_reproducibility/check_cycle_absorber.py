"""Enumerate and verify the two partitions of the cycle absorber in Paper A, §5.
Use --lists to print the full vertex-labelled triangle lists as JSON.
"""
import argparse
import json
from collections import Counter
from itertools import combinations


def edge(u, v):
    assert u != v
    return tuple(sorted((u, v)))


def cycle_edges(vertices):
    return [edge(u, vertices[(i + 1) % len(vertices)]) for i, u in enumerate(vertices)]


def transformer(name, cycles):
    first, second, source, bouquet = [], [], [], []
    private = set()
    branch = 0
    for component, cycle in enumerate(cycles):
        vertices, images = [], []
        for i, u in enumerate(cycle):
            v = cycle[(i + 1) % len(cycle)]
            a, b, c = [f'{name}.{branch}.{label}' for label in 'abc']
            first.append((u, v, a))
            second.extend([(u, a, b), (a, v, c)])
            private.update(edge(x, y) for x, y in [(u,a),(a,v),(u,b),(b,a),(a,c),(c,v)])
            vertices.extend([u,b,a,c])
            images.extend(['hub']+[f'S.{branch}.{j}' for j in range(1,4)])
            branch += 1
        size = len(vertices)
        x = [f'{name}.{component}.x{i}' for i in range(size)]
        for i, u in enumerate(vertices):
            j = (i+1) % size
            v, h, g = vertices[j], images[i], images[j]
            source.append((u, v, x[j]))
            bouquet.append((h, g, x[j]))
            path = [x[i], f'{name}.{component}.p{i}', f'{name}.{component}.q{i}', x[j]]
            private.update(edge(center, z) for center in [u,h] for z in path)
            for t, (z, zz) in enumerate(zip(path,path[1:])):
                private.add(edge(z,zz))
                source.append((h if t%2==0 else u, z, zz))
                bouquet.append((u if t%2==0 else h, z, zz))
    return first+source, second+bouquet, private


def verify(k, reverse=False):
    root = [f'v{i}' for i in range(k)]
    triangles = [[f'm{i+j}' for j in range(3)] for i in range(0,k,3)]
    if reverse:
        root.reverse()
        for t in triangles:
            t.reverse()
    root_edges = set(cycle_edges(root))
    bouquet_edges = {e for i in range(k) for e in cycle_edges(['hub']+[f'S.{i}.{j}' for j in range(1,4)])}
    model_edges = {e for t in triangles for e in cycle_edges(t)}
    f_mode, f_bouquet, f_private = transformer('F',[root])
    m_mode, m_bouquet, m_private = transformer('M',triangles)
    pieces = [f_private, m_private, bouquet_edges, model_edges]
    assert all(a.isdisjoint(b) for a,b in combinations(pieces+[root_edges],2))
    private = set.union(*pieces)
    auxiliary = {x for e in private for x in e}-set(root)
    assert len(private)==105*k and len(auxiliary)==34*k+1
    off = f_bouquet+m_mode
    on = f_mode+m_bouquet+triangles
    for mode, expected in [(off,private),(on,private|root_edges)]:
        multiplicities = Counter(edge(x,y) for tri in mode for x,y in combinations(tri,2))
        assert multiplicities==Counter({e:1 for e in expected})
    return dict(length=k, private_edges=len(private), auxiliary_vertices=len(auxiliary),
                off_triangles=len(off), on_triangles=len(on)),dict(off=off,on=on)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lists',action='store_true')
    args=parser.parse_args()
    results={}
    for k in (3,6,9,12):
        counts,lists=verify(k)
        assert verify(k,True)[0]==counts
        results[k]=lists if args.lists else counts
    print(json.dumps(results,indent=2))

