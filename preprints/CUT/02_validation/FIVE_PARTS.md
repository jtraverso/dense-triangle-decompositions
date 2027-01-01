# The five-part example and Liu's local test

The calculation in Section 1.1 is independent of the counting proof. Let $A$ have size $(1/4+x)n$. Each other part has size $(3/16-x/4)n$. Take rational $0<x<\min(\xi,1/100)$ and a common multiple $n$ making all sizes and $n/16$ multiples of six.

Before deletion, the smallest common neighborhood has size $(9/16-3x/4)n$. The largest degree is $(13/16+x/4)n$. With at most $\eta n$ forbidden triangles per edge, the gap in Liu's test is at least $(1/16-11x/4-3\eta)n>0$ if $\eta\le1/100$. In contrast, the slack of Paper D is at most $-4x$.

Choose $B'$ and $C'$ of size $n/16$ in distinct smaller parts. Delete the edges of the complete bipartite graph between them. We may still use any surviving triangle.

* The only degrees that change drop by $n/16$ to $(3/4+x/4)n$. The minimum remains $(3/4-x)n$ on $A$.
* The removed degrees are even and the number of removed edges is $(n/16)^2$, a multiple of three. The new graph is divisible.
* Each cut loses zero or more edges. The earlier bound on the maximum cut still applies.
* For $u\in A$ and $v\in B'$, the edge $uv$ remains. Its common neighbors were the other three small parts. Exactly $C'$ drops out. Hence $k_{uv}=(1/2-3x/4)n$ and $3k_{uv}-2\deg(v)=-11xn/4$.

The modified example satisfies (2) for sufficiently small $\rho\le 1/100$ and arbitrarily large admissible $n$. It fails a sufficient test for unit demand. Fractional feasibility itself follows from Theorem 1.1. There is no contradiction with [Liu's criterion](https://doi.org/10.5281/zenodo.25820617).

The [finite check](../03_reproducibility/check_five_parts.py) tests the arithmetic on rational instances. Its finite choices of $x$ do not assert an explicit value of the existential constant $\xi$.

The [formal index](../05_formalization/FORMAL_CORRESPONDENCE.md) links the general proofs, including existence at arbitrarily large common orders and the specialization of the counting theorem. The finite check is an independent arithmetic check.
