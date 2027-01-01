# Counting permitted triangle decompositions below the Nash–Williams threshold under a cut condition

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
[ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Paper E · Preprint 1.0 · January 1, 2027**  
<https://doi.org/10.5281/zenodo.25878152> · [Series](https://github.com/jtraverso/dense-triangle-decompositions) · [Papers A–D](https://github.com/jtraverso/dense-triangle-decompositions/blob/main/SERIES.md)

## Abstract

When the minimum degree falls just below $3n/4$, a single cut can prevent a triangle decomposition even when the divisibility conditions hold. For large divisible graphs, Delcourt and Postle allow a small linear loss in degree if the maximum cut stays a fixed fraction below $n^2/4$. How many decompositions remain if we also forbid some triangles? For each sufficiently small $\rho>0$ there are $\xi,\eta>0$ with the following property. Let $G$ have $n$ vertices, $m$ edges, minimum degree at least $(3/4-\xi)n$, and no cut larger than $(1-\rho)n^2/4$. Forbid at most $\eta n$ triangles through each edge. If every degree is even and $3\mid m$, we prove that the number of unordered decompositions into permitted triangles for large $n$ is

$$
 \exp\{S^*-2m/3+O_{\rho,s}(n^{2-s})\}
$$

for every fixed $0<s<1/24$. Here $S^*$ is the maximum entropy of a permitted fractional decomposition. A signed representation of a short cycle may use forbidden triangles. We use the hinges of Delcourt and Postle to replace each occurrence by three paths. Pairing paths of opposite signs at each edge lets us complete the packing using only permitted triangles.

MSC 2020: 05A16, 05B07, 05C70. Keywords: triangle decompositions, maximum entropy, maximum cut, refined absorption.

## 1. The counting problem

In this fifth paper in the series on triangle decompositions and combinatorial enumeration, we return to the counting problem of Paper B [4]. How far can the minimum degree fall if we know the size of the largest cut? Start with a cut that is as large as possible.

Split $n$ vertices into two equal parts and join the two parts completely. Inside each part take a regular graph of degree $n/4-2$. For $24\mid n$ we can do this by joining each vertex in a cyclic order to its $n/8-1$ nearest neighbors in each direction. Every degree is even and the number of edges is

$$
 m=\frac n2\left(\frac{3n}4-2\right)=\frac{3n^2}8-n,
$$

a multiple of three. A triangle covers at most two edges of the cut. We would need to cover $n^2/4$ of them with $m/3$ triangles, and $2m/3=n^2/4-2n/3$. The same calculation rules out fractional weights with sum one at every edge.

The minimum degree here misses $3n/4$ by two. We shall allow a loss linear in $n$ and even forbid some triangles through each edge, provided every cut stays a fixed fraction below $n^2/4$.

Let $G=(V,E)$ be a labeled simple graph with $n$ vertices and $m$ edges. Let $H$ be a family of triangles of $G$. We call its members *faces* or *permitted triangles*. For $uv\in E$ put

$$
 L_{uv}=\{w:uvw\in H\},\qquad k_{uv}=|L_{uv}|,\qquad
 f_{uv}=|(N(u)\cap N(v))\setminus L_{uv}|.
$$

Thus $f_{uv}$ counts only forbidden triangles whose three edges are present. Write $\mathcal D$ for the set of unordered partitions of $E$ into faces. An edge set is *divisible* if its size is a multiple of three and all its vertex degrees are even.

Let $M$ be the edge–face incidence matrix, with $M_{eT}=1$ if $e\subset T$ and zero otherwise. We use natural logarithms and $0\log 0=0$. Write

$$
 b=m/3,\qquad S(x)=-\sum_{T\in H}x_T\log x_T,\qquad
 S^*=\max_{x\ge0,\ Mx=\mathbf1}S(x). \tag{1}
$$

Summing the edge equations gives $\sum_T x_T=b$. This identity also explains the obstruction in the opening example. Any cut has size at most $2b$ if (1) is feasible.

**Theorem 1.1.** For every sufficiently small $\rho>0$ there are $\xi,\eta>0$ with the following property. Fix $0<s<1/24$. For all sufficiently large $n$, suppose

$$
 \delta(G)\ge(3/4-\xi)n,\qquad
 \operatorname{MaxCut}(G)\le(1-\rho)n^2/4,\qquad
 f_{uv}\le\eta n\quad(uv\in E). \tag{2}
$$

Then (1) has a strictly positive maximizer and

$$
 |\mathcal D|\le \exp\{S^*-2b+O_\rho(n^{3/2})\}. \tag{3}
$$

If $E$ is divisible, then $\mathcal D\ne\varnothing$ and

$$
 \left|\log|\mathcal D|-(S^*-2b)\right|\le K_{\rho,s}n^{2-s}. \tag{4}
$$

The order threshold depends only on $\rho,s$.

For an example strictly below $3n/4$, take a complete five-partite graph. Let one part have proportion $1/4+x$ and the other four proportion $3/16-x/4$ each, where $x$ is rational and $0<x<\min(\xi,1/100)$. Choose $n$ so that all five sizes are multiples of six. The graph is divisible and has minimum degree $(3/4-x)n$.

Holding the positions of the other four parts fixed, the size of the cut is affine in the number of vertices of the remaining part on one side. We can therefore maximize the cut without splitting any part. The largest union of parts of size at most $n/2$ has proportion $7/16+3x/4$. The maximum cut as a fraction of $n^2/4$ is

$$
 1-4(1/16-3x/4)^2<0.99.
$$

For $\rho\le 1/100$ the cut condition holds. In three different parts mark $\lfloor\eta n/2\rfloor$ vertices each, decreasing $\eta$ if necessary. We may forbid every triangle with one marked vertex in each of these parts. A pair of marked vertices loses at most $\lfloor\eta n/2\rfloor$ choices of its third vertex.

### 1.1. Relation to earlier work

Delcourt and Postle [1] proved the Nash–Williams conjecture for large graphs. When all triangles are permitted, their Theorem 1.7 already gives existence for large divisible graphs under the first two bounds in (2), with a suitable choice of $\xi$. We use two ingredients of their proof. Theorem 2.6 gives bounded fractional weights on ordinary triangles. Lemma 14.4 supplies hinges rooted at two triangles with a common edge. We use the ordered count in [7], stated as Proposition 5.1 below. We delete edges to vary the fractional demands and add vertices to reach the degree required for the hinge count.

Delcourt, Lesgourgues, and Postle [2] measure two deficiencies. Write $\delta(G)\ge(1-d_1)n$ and $f_{uv}\le d_2n$. Papers A and B [3, 4] treat the region $d_1/(137/637)+d_2/(137/500)<1$ with fixed slack. Paper A characterizes existence by membership of $\mathbf1$ in the integer span of the permitted columns. Paper B counts decompositions under that condition. Even at $d_2=0$ this region requires minimum degree greater than $(500/637)n$. Paper C [13] treats the case where every edge is present. It determines the exact codegree threshold for a Steiner triple system and describes the obstructions near it.

Paper D [14] asks how far the edge demands can vary independently. Put $\sigma=1-4d_1-3d_2$. For $\sigma>0$, every demand vector within $\sigma/3$ of $\mathbf1$ in the maximum norm is feasible. The largest universal radius is asymptotic to $\sigma/2$ as $\sigma$ tends to zero. The Lean companion to [14] also proves the entropy upper bound in (3) throughout this region, with the constant depending on $\sigma$.

Neither density hypothesis implies the other. With all triangles permitted, the complete graph has positive slack for large $n$, but its largest cut has $\lfloor n^2/4\rfloor$ edges and violates (2) for any fixed $\rho>0$ once $n$ is large. In the other direction, the cut bound of Delcourt and Postle lets us vary demands even when $4d_1+3d_2>1$.

In the five-part example, $d_1\ge1/4+x$, so $\sigma\le-4x$ even if we permit every triangle. Yet Liu's local criterion [15] still gives fractional feasibility at unit demand. Indeed, each edge has at least $(9/16-3x/4)n$ common neighbors, and the maximum degree is $(13/16+x/4)n$. Thus $3k_{uv}-2\max\{\deg u,\deg v\}\ge(1/16-11x/4-3\eta)n>0$ for $\eta\le1/100$.

A small change makes the local test fail as well. Choose $n$ so that $n/16$ is also a multiple of six. In each of two smaller parts select $n/16$ vertices and delete all edges between the two selected sets. This removes an even number of edges at each affected vertex and a multiple of three in total. No cut grows. The affected degrees fall to $(3/4+x/4)n$. Take $u$ in the largest part and $v$ in one of the two sets. Even with all triangles permitted, $k_{uv}=(1/2-3x/4)n$, so $3k_{uv}-2\deg v=-11xn/4<0$. Theorem 1.1 still counts the decompositions.

Lemma 2.1 gives the variation in demands needed to control the weights. For the lower bound, Proposition 1.2 provides one absorber for all divisible remainders in a sparse reserve. Ordinary divisibility then suffices in (4).

The entropy term and the correction of two per block also occur in the enumeration of perfect matchings in Dirac hypergraphs by Kwan, Safavi, and Wang [5]. In our matching problem the $m$ vertices are the graph edges, and the hyperedges are the permitted triangles. Its degrees are of order $\sqrt m$, and any pair lies in at most one hyperedge. We use the exposure and packing arguments of Paper B in this range. The changes concern the weights available to the packing and the completion of its remainder.

### 1.2. The choice that must be made in advance

We identify a graph on $V$ with its edge set when taking unions or differences. Write $\Delta X$ for the maximum degree of an edge set $X$. A partition of a subset of $E$ is always required to use faces of $H$ unless we explicitly allow ordinary triangles.

**Proposition 1.2.** Choose $\xi,\eta$ sufficiently small in terms of $\rho$ and suppose (2) holds. Fix $0<\zeta<1/4$. For all sufficiently large $n$ and every $X\subseteq E$ with $\Delta X\le2n^{1-\zeta}$ there is an $A\subseteq E\setminus X$ with

$$
 \Delta(X\cup A)=O_{\rho,\zeta}(n^{1-\zeta}) \tag{5}
$$

such that $A\cup R$ has a permitted partition for every divisible $R\subseteq X$.

We reserve $X$ and set $A$ aside before running the packing. After the packing stops we use two edges of $X$ to cover each remaining edge outside $X\cup A$. Only then do we know the unused set $R$. Why include $R=\varnothing$ in Proposition 1.2? It tells us that $A$ itself has a partition. At the end we know that $A\cup R$ is divisible, and subtracting $A$ gives divisibility of the remainder we actually have.

Consider just the three edges of a forbidden triangle. They form a divisible set, and the triangle itself represents them at cost one in a signed sum of ordinary triangles. Yet we cannot use that triangle in either of the two partitions we need. In Sections 4–6 we construct both partitions on the same auxiliary edges. We begin with the weights for the packing, which will run on the graph left after we delete $X\cup A$.

## 2. Varying the edge demands

Fix $\rho$ as in Theorem 1.1. We shall take $\xi=\eta=h$ for a sufficiently small $h=h(\rho)>0$. We fix all upper bounds on $h$ before choosing the packing exponents. We may suppose $h\le1/4096$. Through Section 3 we allow the weaker degree bound $(3/4-2h)n$, keeping the other two bounds of (2) with $\eta=h$. This leaves room to delete up to $hn$ edges at each vertex. On deleting edges we retain every face whose three edges survive. The numbers $f_{uv}$ on surviving edges and the size of every cut cannot increase. Unless otherwise indicated, constants in Sections 2–5 may depend on $\rho$.

A vector $w$ of face weights puts load $(Mw)_e$ on edge $e$. A bound on the individual weights for unit loads will follow from the ability to vary all the loads at once.

**Lemma 2.1.** There are $\tau,c,C>0$ depending only on $\rho$ such that every demand vector $z$ with $\|z-\mathbf1\|_\infty\le\tau$ has a solution of

$$
 Mw=z,\qquad c/n\le w_T\le C/n\quad(T\in H). \tag{6}
$$

**Proof.** Apply [1, Theorem 2.6] with parameter $\rho/2$. It gives $\varepsilon>0$ and $C_0\ge1$. Every spanning subgraph of $G$ with minimum degree at least $(3/4-\varepsilon)n$ has a fractional decomposition on its ordinary triangles with weights at most $C_0/n$. Otherwise that subgraph would have a cut of size at least $(1-\rho/2)n^2/4$, contrary to (2).

Fix an integer $\ell\ge4/\varepsilon$ and put

$$
 \kappa=\frac1{2\ell},\qquad C_2=(1+\kappa)C_0.
$$

Take $2h\le\varepsilon/2$ and $C_2h\le \kappa/4$. Number the vertices from $0$ to $n-1$ and give an edge the sum of its endpoint numbers modulo $\ell$ as its color. At any vertex the neighbors along edges of one color all have the same residue. Each color therefore has maximum degree at most $\lfloor n/\ell\rfloor+1\le\varepsilon n/2$ for large $n$.

Consider the set of loads $M[0,C_2/n]^H$. To show that this compact convex set contains a box, we compare the maxima of every linear functional on the two sets. For a real vector $y$ on the edges put

$$
 P_+=\sum_{y_e>0}y_e,\qquad P_-=-\sum_{y_e<0}y_e.
$$

One color accounts for at least $P_-/\ell$ of the negative mass. Delete the negative edges of that color. Every edge with positive coefficient survives. The degree estimate still allows us to apply [1, Theorem 2.6].

Multiply its weights by $1+\kappa$ and assign zero to triangles lost in the deletion. The scalar product of $y$ with the resulting loads is at least

$$
 (1+\kappa)(P_+ - P_- + P_-/\ell)\ \ge\ P_+ - P_- + \kappa(P_+ + P_-), \tag{7}
$$

since $1/\ell=2\kappa$. At this point a forbidden triangle can still have positive weight. Setting all such weights to zero removes at most $C_2h$ from any one edge load. In direction $y$ we lose at most $C_2h\|y\|_1$. The remaining weights belong to $[0,C_2/n]^H$ and give scalar product at least

$$
 \langle y,\mathbf1\rangle+(3\kappa/4)\|y\|_1.
$$

This is the maximum of the functional on the box of radius $3\kappa/4$ about $\mathbf1$. Separation proves the inclusion. In particular we have the box of radius $\kappa/2$.

Finally put $\kappa/(4n)$ on every face. Its contribution at any edge is at most $\kappa/4$. If $\|z-\mathbf1\|_\infty\le \kappa/4$, subtract these contributions, solve the remaining demand in the box of radius $\kappa/2$, and add the initial weights back. This gives (6) with $\tau=c=\kappa/4$ and $C=C_2+\kappa/4$. $\square$

The color used in (7) can depend on the entire vector $y$. We need only one such deletion to test a direction. We never require an integral decomposition of a graph obtained by that deletion.

## 3. The weights of individual faces

Let $\nu$ be a solution of (6) at unit demand. Maximizing entropy can increase the weight of a face, so the bounds on $\nu$ do not by themselves give the same bounds on the maximizer. We use the edge potentials of [4, Section 2]. In Paper D [14, Proposition 8.1] varying the demands in a small box bounds the sum of the absolute values of the potentials. Here Lemma 2.1 supplies that neighborhood. To bound each potential at the smaller degrees in (2), we estimate the two endpoint contributions together.

**Lemma 3.1.** The maximizer $\mu$ in (1) is unique and positive. There are real numbers $\lambda_e$ such that

$$
 \log(n\mu_T)=\sum_{e\subset T}\lambda_e,\qquad
 |\lambda_e|\le B,\qquad c_1/n\le\mu_T\le C_1/n, \tag{8}
$$

where $B,c_1,C_1$ depend only on $\rho$ and $c_1>0$.

**Proof.** Each feasible weight is at most one. Compactness and strict concavity give existence and uniqueness. At a zero coordinate the directional derivative toward $\nu$ is $+\infty$, whereas the positive coordinates have finite derivatives. Hence $\mu$ is positive. The derivative at $\mu$ vanishes on $\ker M$, so it belongs to the row space of $M$. Since each column contains three ones, this space contains the constant vectors. We obtain the first identity in (8).

**The sum over all edges.** For positive vectors put

$$
 D(p\|q)=\sum_T\bigl(p_T\log(p_T/q_T)-p_T+q_T\bigr).
$$

Each summand is nonnegative. Take $q_T=1/n$. The cross term in the following calculation vanishes because $M(\nu-\mu)=0$ and $\log(n\mu)=M^{\mathsf T}\lambda$. Thus

$$
 D(\nu\|\mu)+D(\mu\|q)=D(\nu\|q)=O(n^2).
$$

In particular $\sum_T\nu_T\log(n\mu_T)=\sum_T\nu_T\log(n\nu_T)-D(\nu\|\mu)$ is bounded below by $-O(n^2)$. The sum of the positive parts of $\log(n\mu_T)$ is at most $n\sum_T\mu_T=nb$. The upper bound on $\nu$ controls the positive parts in the weighted sum, and its lower bound now controls the negative parts. We conclude that $\sum_T|\log(n\mu_T)|=O(n^3)$.

Apply (6) to $\mathbf1\pm\tau\operatorname{sgn}(\lambda)$ and denote the solutions by $w^\pm$. Subtracting their loads and interchanging sums gives

$$
 2\tau\sum_e|\lambda_e|
 =\sum_T(w_T^+-w_T^-)\log(n\mu_T)=O(n^2). \tag{9}
$$

**The sum at one vertex.** Write $s_u=n^{-1}\sum_{v\in N(u)}|\lambda_{uv}|$. The estimate (9) gives $\sum_u s_u=O(n)$, which still allows a single $s_u$ to grow with $n$. For each $uv\in E$, at most $(1/4+2h)n$ vertices fail adjacency at each end, so

$$
 k_{uv}\ge (1/2-5h)n\ge7n/16.
$$

Summing $|\lambda_{uw}|+|\lambda_{vw}|$ over $w\in L_{uv}$ gives at most $n(s_u+s_v)$. If $s_u+s_v=0$, every summand vanishes. Otherwise at most $n/8$ summands exceed $8(s_u+s_v)$. At least $n/4$ choices remain. Their contribution to the unit load at $uv$ is at least $\exp(\lambda_{uv}-8s_u-8s_v)/4$. Hence

$$
 \lambda_{uv}\le\log 4+8s_u+8s_v. \tag{10}
$$

Fix $u$. On the faces through $u$ replace the two incident potentials by $-8s_v$ and $-8s_w$, keeping the opposite potential. By (10) at $vw$, the comparison weights satisfy

$$
 q'_{uvw}=n^{-1}\exp(\lambda_{vw}-8s_v-8s_w)\le4/n.
$$

Each opposite edge occurs once and each $s_v$ occurs at most $n$ times. By (9), $\sum_{T\ni u}|\log(nq'_T)|=O(n^2)$. With $D_u$ denoting the sum restricted to these faces we obtain $D_u(\nu\|q')=O(n)$ from (6).

Only the potentials of edges incident with $u$ changed. The cross term therefore involves only the loads of those edges, where $\nu$ and $\mu$ agree. With $a_v=-8s_v-\lambda_{uv}$ we have

$$
 \sum_{T\ni u}(\nu_T-\mu_T)\log(q'_T/\mu_T)
 =\sum_{v\in N(u)} a_v\sum_{T\supset uv}(\nu_T-\mu_T)=0.
$$

It follows that $D_u(\nu\|\mu)+D_u(\mu\|q')=D_u(\nu\|q')$. Also $2\sum_{T\ni u}\mu_T=\deg(u)$, and the same holds for $\nu$. The positive and negative part estimates used above now give

$$
 \sum_{T\ni u}|\log(n\mu_T)|=O(n^2). \tag{11}
$$

**Recovering the individual potentials.** In the link of $u$ the vertices are $N(u)$ and the edges are the pairs $vw$ with $uvw\in H$. Put $l_v=\lambda_{uv}$. By the first identity in (8), (9), and (11),

$$
 \sum_{vw\text{ in the link}}|l_v+l_w|
 \le\sum_{T\ni u}|\log(n\mu_T)|+\sum_e|\lambda_e|=O(n^2).
$$

Writing $d_u=\deg(u)$, the minimum degree of this link is at least $d_u-(1/4+3h)n$. Any two vertices in it have at least $d_u-2(1/4+3h)n\ge n/8$ common neighbors. Each vertex therefore lies in $\Omega(n^2)$ triangles of the link. On each such triangle $vwz$ we have

$$
 2|l_v|\le |l_v+l_w|+|l_v+l_z|+|l_w+l_z|.
$$

Sum over triangles and choices of the distinguished vertex. Each link edge occurs $O(n)$ times on the right. Dividing by the lower bound on the number of triangles through a vertex gives $\sum_v|l_v|=O(n)$. This bounds $s_u$ uniformly.

Now (10) gives $\lambda_e\le U$ for a constant $U>0$. At most $n$ faces meet $e$, each of weight at most $\exp(\lambda_e+2U)/n$. Their sum is one, so $\lambda_e\ge-2U$. Substituting in (8) proves the weight bounds. $\square$

Paper D [14, Theorem 8.3] gives a quadratic expansion for the change in the fractional optimum when we delete the edges of a prescribed packing. Here we shall delete a reserve and an absorber before choosing any packing. Their union need not have a permitted partition. We need only a one-sided bound, but it must apply to any sparse deletion.

We adapt the deletion argument of Paper B [4, Lemma 4.1]. The cut bound survives deletion, and the degree margin set aside in Section 2 lets us apply Lemma 2.1 again.

**Lemma 3.2.** Suppose $G,H$ satisfy (2) with $\xi=\eta=h$. Delete edges of maximum degree $d=o(n)$ and let $J$ denote the remaining graph with its surviving faces. Put $b_J=|E(J)|/3$. Then

$$
 (S^*-b\log n)-(S_J^*-b_J\log n)\le O_\rho(nd). \tag{12}
$$

**Proof.** Restrict the maximizing weights to $J$. At a surviving edge $uv$ a lost face must have lost an edge at $u$ or at $v$. The vector $z$ of load deficits thus satisfies $\|z\|_\infty\le2C_1d/n$. If $z\ne0$, use Lemma 2.1 on $J$ to cover the two demands $\mathbf1\pm\tau z/\|z\|_\infty$. Subtract the second cover from the first and multiply by $\|z\|_\infty/(2\tau)$. This adds exactly the missing loads and changes each weight by $O(d/n^2)$. If $z=0$, take zero correction.

Since $d=o(n)$, every corrected weight remains between $c_1/(2n)$ and $2C_1/n$. On this interval the derivative of $-x\log(nx)$ is bounded. The correction costs $O(nd)$ over the surviving faces, and the $O(n^2d)$ lost faces cost $O(1/n)$ each in normalized entropy. The entropy of the corrected weights is a lower bound for $S_J^*$, which gives (12). $\square$

Since $0\le b-b_J\le nd/6$, we shall use (12) in the form

$$
 S_J^*-2b_J\ge S^*-2b-O_\rho(nd\log n). \tag{13}
$$

**How much can the normalized entropy increase?** Let $D$ be the set of deleted edges. Extend a maximizer on $J$ by zero on the lost faces. The load changes by $-1$ on each edge of $D$ and by zero elsewhere. The tangent to $-x\log(nx)$ at $\mu_T$ has slope $-1-\sum_{e\subset T}\lambda_e$ by (8). Summing the tangent inequalities over the faces, we obtain

$$
 (S_J^*-b_J\log n)-(S^*-b\log n)
 \le \sum_{e\in D}(\lambda_e+1/3)\le (B+1/3)|D|.
$$

The term $1/3$ comes from the drop in total weight, $b-b_J=|D|/3$. This bound only requires that the remaining demands be feasible. For the reverse bound in (12), the repair above still works when $d\le\varepsilon n$ for a sufficiently small $\varepsilon=\varepsilon(\rho)>0$. Indeed, we can take $\varepsilon\le h$ and keep the correction below $c_1/(2n)$ on every surviving face. Since $|D|\le nd/2$, the absolute change in normalized entropy is $O_\rho(nd)$ throughout this range.

## 4. A signed representation of a small edge set

Let $P$ be a divisible set of at most twelve edges. We want a bounded set of additional edges $A_P$ such that both $A_P$ and $A_P\cup P$ have permitted partitions. The first step uses all the triangles of the graph. We write $[e]$ for an edge unit vector and $[T]$ for the sum of the three unit vectors of a triangle. The cost of an integer combination of triangles is the sum of the absolute values of its coefficients.

We give the argument for the signed certificate because the small loss in the degree hypothesis is relevant here. Lemma A.1 of [6] is stated at minimum degree $3n/4$. We use the quantitative version in the accompanying development [7]. Under our cut hypothesis the estimates in its common neighborhoods take a short form.

**Lemma 4.1.** Let $F$ be a graph of order $N$ with

$$
 \delta(F)\ge(3/4-\epsilon)N,\qquad
 \operatorname{MaxCut}(F)<(1-\alpha)N^2/4,
 \qquad 0<\alpha\le1,\quad 0\le10^6\epsilon\le\alpha^2.
$$

If $P\subseteq E(F)$ is divisible, then

$$
 \mathbf1_P=\sum_{i=1}^k\iota_i[T_i],\qquad
 \iota_i\in\{-1,1\},\qquad k\le16741|P|, \tag{14}
$$

where the $T_i$ are ordinary triangles of $F$, with repetitions allowed.

**Proof.** Write $q=(1/4+\epsilon)N$. Any two vertices have a common neighborhood $S$ of size at least $N-2q$, and $\delta(F[S])\ge|S|-q$. We first check that $F[S]$ is connected and contains a triangle.

If $F[S]$ is disconnected, every component has size at most $q$, since a vertex outside the component but in $S$ misses all of it. If $F[S]$ is triangle-free, for each $x\in S$ choose a neighbor $y$ in $S$ (which exists since $|S|-q>0$). The two neighborhoods in $S$ are disjoint and $y$ has at least $|S|-q$ neighbors there. In either case every vertex of $S$ has at most $q$ neighbors in $S$ and at least $N-2q$ outside it. The cut at $S$ would have size at least

$$
 (N-2q)^2=(1-4\epsilon)^2 N^2/4\ge(1-\alpha)N^2/4,
$$

a contradiction. This is where we use the cut bound in the certificate.

**Parity.** Any two vertices of $S$ can be joined in $F[S]$ by a path of length at most 14. In fact, the closed neighborhoods at positions $0,3,6,\ldots$ on a shortest path are disjoint. Each has more than $|S|/5$ vertices, so five of them would already exceed $|S|$. We keep the bound 14 in the cost calculation.

For a closed walk $abcda$ choose such a path from $b$ to $d$ in the common neighborhood of $a,c$. For each path edge $xy$ take $axy$ and $cxy$. Modulo two the path edges disappear, as do the spokes to its internal vertices. The four boundary edges remain. If $a=c$ or $b=d$, the walk is already zero modulo two. The cost is at most 28.

For a closed walk $v_0v_1v_2v_3v_4v_0$ choose a common neighbor $y$ of $v_0,v_2,v_3$. There are at least $N-3q>0$ choices. Modulo two the walk is the sum of the two four-edge walks

$$
 v_0v_1v_2yv_0,\qquad v_0yv_3v_4v_0
$$

and the triangle $v_2v_3y$. Its cost modulo two is at most $28+28+1=57$.

Fix a vertex $v_0$ and a two-edge walk $\pi_v$ from $v_0$ to each $v$, allowing a return to $v_0$. Close each $uv\in P$ by following $\pi_u$, then $uv$, then the reverse of $\pi_v$. Each $\pi_v$ occurs an even number of times. Applying the preceding calculation to these five-edge walks gives

$$
 \mathbf1_P=g+2U,\qquad
 \operatorname{cost}(g)\le57|P|,\qquad
 \|U\|_1\le\frac{|P|+3\cdot57|P|}{2}=86|P|, \tag{15}
$$

where $U$ is integral. Each triangle has three edges. Summing (15) over the edges gives $3\mid\sum_e U_e$.

**Moving a doubled edge.** Make a graph whose vertices are the edges of $F$. Join two edges if they are opposite in a copy of $K_4$. Such a step realizes

$$
 2([ab]-[cd])=[abc]+[abd]-[acd]-[bcd]. \tag{16}
$$

We verify connectivity. For an edge $uv$, take a triangle $abc$ in its common neighborhood. Both $uv,bc,ua$ and $uv,bc,va$ are paths in the new graph. If $x,y$ are adjacent in the common neighborhood, the opposite pairs $ux,vy$ and $vx,uy$ propagate the two connections from $x$ to $y$. Connectivity of the common neighborhood therefore connects $uv$ to all its spokes. Two incident edges $uv,uw$ have a common neighbor $z$ of $u,v,w$, so each connects to $uz$. The graph $F$ is connected since every pair has a common neighbor.

With $S=N_F(u)\cap N_F(v)$, the degree at $uv$ in the new graph is $e(F[S])\ge |S|(|S|-q)/2\ge N^2/20$. There are at most $N^2/2$ vertices. The disjoint closed neighborhoods at every third position on a shortest path rule out a shortest path of length 30 or more. Thus (16) represents any $2([e]-[f])$ at cost at most $4\cdot29=116$.

Fix a triangle $T$ with edges $f_0,f_1,f_2$. The identity

$$
 6[f_0]=2[T]-2([f_1]-[f_0])-2([f_2]-[f_0])
$$

costs at most 234. Writing $\sum_e U_e=3j$, we obtain

$$
 2U=\sum_e U_e\,2([e]-[f_0])+6j[f_0].
$$

Since $3|j|\le\|U\|_1$, the cost is at most $(116+234/3)\|U\|_1$. Equation (15) now gives $57+194\cdot86=16741$ per edge of $P$. Expanding the coefficients gives (14). $\square$

**Keeping a vertex free.** When constructing many of these representations we will have a set $Z$ of vertices already used too often. We cannot exclude a vertex of $Z$ if it is an endpoint of $P$. We take $F$ to be the subgraph of $G$ induced by

$$
 (V\setminus Z)\cup V(P), \tag{17}
$$

where $V(P)$ denotes the endpoints of $P$. Here we start from (2) with $\xi=h$, so $\delta(G)\ge(3/4-h)n$. Removing at most $hn$ vertices leaves $N=|V(F)|\ge(1-h)n$ and $\delta(F)\ge(3/4-2h)n$. Since $N\le n$, we can use the weaker bound $(3/4-4h)N$ in Lemma 4.1. Every cut of $F$ extends to one of $G$ without losing edges. For $h\le\rho^2/10^9$ we have

$$
 (1-\rho)n^2<(1-\rho/2)N^2,\qquad 10^6\cdot4h\le(\rho/2)^2.
$$

Thus Lemma 4.1 applies with $\alpha=\rho/2$ and $\epsilon=4h$. Deletion in (17) takes place before choosing the certificate. A vertex used in an ordinary triangle of (14) may later be the endpoint of several new edges, even when it lies outside $V(P)$.

## 5. Replacing a forbidden triangle

From now on we use (2) with $\xi=\eta=h$ as fixed above, subject also to the restrictions in this section. The two ordinary triangles $abc$ and $abx$ share the edge $ab$. Removing that edge leaves the paths $acb$ and $axb$. A *hinge* for these paths is a set $B$ of private edges, disjoint from the paths, together with partitions of

$$
 B\cup\{ac,bc\}\qquad\text{and}\qquad B\cup\{ax,bx\}. \tag{18}
$$

Table 1 gives the two models we use, with their partitions. In the table $a,b,c,x$ are fixed, $u,v,w,z$ are new, and a string of three letters denotes a triangle.

| Model | Path $acb$ | Path $axb$ |
| --- | --- | --- |
| 1 | $cau, xuv, cvw, xwz, czb$ | $xau, cuv, xvw, cwz, xzb$ |
| 2 | $uac, bcv, uvw, bwz, uzx$ | $ucv, bvw, uwz, bzx, uxa$ |

**Table 1.** Two partitions on the same thirteen private edges. The second model also occurs with $a$ and $b$ interchanged.

The private edges in the first row are the five edges of $auvwzb$ and all eight edges from $c,x$ to $u,v,w,z$. In the second row they are

$$
 bv,bw,bz,\quad ua,uc,uv,uw,uz,ux,\quad cv,vw,wz,zx.
$$

In each column of that row, the five triangles cover these thirteen edges and the two edges of the indicated path exactly once. In either model all ten faces meet the new vertices. The two faces on $ac,bc$ have distinct new third vertices.

We need many choices of the four new vertices because we will discard a choice if even one of the ten faces is forbidden. Delcourt and Postle [1, Lemma 14.4] prove that there are many hinges. The proof in [7] counts walks of length four and gives the following estimate for ordered quadruples.

Let $T(j)$ denote the balanced complete bipartite graph on $j$ vertices and $\overline T(j)$ its complement. For $N_1=\lfloor N/2\rfloor$ and $N_2=N-N_1$, the three exceptional graphs are

$$
 T(N_1)+T(N_2),\qquad \overline T(N_1)+T(N_2),\qquad \overline T(N_1)+\overline T(N_2),
$$

where $+$ joins the two graphs by all possible edges. Edit distance counts edge additions and deletions, minimized over relabelings.

**Proposition 5.1** [7, ordered hinge count]. For every sufficiently small $\gamma>0$ there is a $c_0=c_0(\gamma)>0$ with the following property. Let $F$ have sufficiently large order $N$, minimum degree at least $3N/4$, and edit distance greater than $\gamma N^2$ from each exceptional graph. Fix four distinct vertices $a,b,c,x$, in this order, with

$$
 ab,ac,bc,ax,bx\in E(F).
$$

Consider three configurations, namely row 1 of Table 1, row 2, and row 2 with $a$ and $b$ interchanged. One configuration admits at least $c_0N^4$ ordered quadruples $(u,v,w,z)$ for which the eight vertices $a,b,c,x,u,v,w,z$ are distinct and all thirteen private edges belong to $F$. Extra edges are allowed.

*Outline of the count in [7].* First allow repeated vertices. Put $D=N_F(c)\cap N_F(x)$, so $|D|\ge N/2$. For row 1 count walks $auvwz$ with $u,v,w,z\in D$ and $z$ adjacent to $b$. If there are few such walks, the stability argument in [7] forces $|D|$ close to $N/2$ and $F[D]$ close to a balanced complete bipartite graph or its complement. For row 2 fix $u\in D\cap N_F(a)$ and count walks $cvwzx$ with $v,w,z$ in $(N_F(u)\cap N_F(b))\setminus D$. For many choices of $u$ this set contains nearly all of the other half. Few walks again force one of the same two structures there. The minimum degree then forces nearly all edges between the halves. With the tolerances chosen in [7], the resulting edit distance to one of the three joins is at most $\gamma N^2$. Hence some model has $\Omega_\gamma(N^4)$ realizations. Requiring distinct vertices costs at most $22N^3$ choices, from sixteen possible coincidences with a root and six among new positions.

We need $ab$ to apply the count, although neither partition in (18) uses it. Since the count concerns ordinary triangles, we must still check permission in both columns.

**Lemma 5.2.** Suppose (2) holds with $\xi=\eta=h$ sufficiently small in terms of $\rho$. Let $a,b,c,x$ be distinct with $ab,ac,bc,ax,bx\in E$. Let $Q$ be a graph of edges to avoid, with $\Delta Q\le hn$, and let $Z'$ have size at most $2hn$. For large $n$ one can realize a row of Table 1, allowing the indicated interchange, with all four new vertices outside $Z'$, all private edges outside $Q$, and all faces permitted in both partitions.

**Proof.** The minimum degree in (2) may fall short of the one in Proposition 5.1. We make up the difference by adding vertices. We will discard every quadruple that uses one of them.

Choose $\gamma\le\rho/64$ small enough for Proposition 5.1. Adjoin $j_0=\lceil4hn\rceil$ vertices, all adjacent to each other and to every original vertex. With $N=n+j_0$, the degree of an old vertex is at least $(3/4-h)n+j_0\ge3N/4$. A new vertex has degree $N-1$. Since $j_0\le5hn$ for large $n$ and $h\le\rho/4096$, every cut has size at most

$$
 (1-\rho)n^2/4+j_0N\le (1/4-\rho/8)N^2.
$$

Each exceptional graph has a cut of size $\lfloor N^2/4\rfloor$. Editing at most $\gamma N^2$ edges would leave more edges across that cut than the displayed bound permits.

Apply Proposition 5.1 in the enlarged graph and fix the row and orientation it supplies. Choices using an added vertex account for at most $4j_0N^3$ ordered quadruples. For the remaining choices consider one prescribed face. Fix three of the four new positions, leaving a position of that face free. Its other two vertices must form an edge of $G$, so at most $hn$ values of the free position give a forbidden face. The same argument with one endpoint of a private edge free costs at most $\Delta Q$ values. Including the vertex exclusions, the total loss is at most

$$
 (4j_0+10hn+13\Delta Q+4|Z'|)N^3
 \le51hnN^3<c_0N^4 \tag{19}
$$

when $h\le c_0/4096$. Thus a single choice works in both columns. $\square$

### 5.1. The three paths left by one occurrence

**Lemma 5.3.** Under (2) with $\xi=\eta=h$, let $P\subseteq E$ be divisible with $|P|\le12$. Suppose $|Z|\le hn$ and $\Delta Q\le hn/2$. For $n$ sufficiently large there is a set $A_P$ of bounded size disjoint from $P\cup E(Q)$ such that $A_P$ and $A_P\cup P$ have permitted partitions. Every endpoint of $A_P$ in $Z$ belongs to $V(P)$.

**Proof.** Take the signed representation (14) in (17). We regard equal triangles at different indices as separate occurrences. We use the pairing argument of [8, Lemma SC], checking the permissions for both partitions and for the triangles that close the unpaired paths.

For occurrence $i$, say $abc$, choose a new $x$ so that $abx$ is permitted. Avoid $Z$, all vertices of the certificate and of $P$, and all previous auxiliary vertices of this piece. Require $ax,bx$ to be unused and outside $Q$. Before the exclusions there are at least $(1/2-2h)n$ common neighbors of $a,b$. The exclusions cost at most $|Z|+2\Delta Q+hn+O(1)$. The constant is uniform because $k\le12\cdot16741$.

Use Lemma 5.2 for $a,b,c,x$. Exclude all the vertices just specified and $x$ from the four new positions, and protect $P$, $Q$, and every edge already placed in $A_P$. This includes the two edges analogous to $ax,bx$ from each earlier occurrence. Protect $ax,bx$ as well. These additions cost $O(1)$ in the size and degree bounds throughout this piece. If $B$ denotes the thirteen private edges, set

$$
 B_i=B\cup\{ax,bx\}.
$$

In the *closed* state use the column for $axb$ in Table 1. It partitions all fifteen edges of $B_i$. In the *open* state start with the column for $acb$ and remove the faces on $ac$ and $bc$. Call them $acy$ and $bcz'$ respectively. The three remaining faces cover nine edges of $B_i$ and leave precisely the paths

$$
 axb,\qquad ayc,\qquad bz'c. \tag{20}
$$

Figure 1 shows the three paths. Each can be closed by its corresponding edge of $abc$. The last two closures are the faces just removed. The first one is $abx$, whose permission we checked when choosing $x$.

![Three open paths and the three edges that can close them](figures/paths.png)

**Figure 1.** The six solid edges are uncovered in the open state. Each dashed edge identifies one path. Only an unpaired path uses its dashed edge in the final partition.

### 5.2. Pairing along an edge

Fix an edge $uv$ of the certificate. Let $j_+$ and $j_-$ count its positive and negative occurrences. Reading (14) at $uv$ gives

$$
 j_+-j_-=\mathbf1_P(uv).
$$

Every edge of $P$ must occur in (14), since its coordinate is one. Pair the $j_-$ negative paths with distinct positive paths at $uv$. For example, if $j_+=3$ and $j_-=2$, we have two pairs and a single positive path left over. In this case $uv$ belongs to $P$. If $uv$ lies outside $P$ all paths at $uv$ are paired.

For each pair the two paths have distinct internal vertices, since their occurrences used different auxiliary vertices. The edge $uv$ is present in $G$, and the paths give the other four edges needed in Lemma 5.2. For the new hinge again protect $P$, $Q$, and every edge already placed in $A_P$, including both paths. As before, choose the four new vertices outside $Z$, the vertices of the certificate and of $P$, and all previously used auxiliary vertices. The thirteen new edges can be partitioned together with either path. Table 2 shows how we make the choices for the whole piece.

| Use | Partition of $A_P$ | Partition of $A_P\cup P$ |
| --- | --- | --- |
| Positive occurrences | Closed | Open |
| Negative occurrences | Open | Closed |
| Each pair hinge | Covers the negative path | Covers the positive path |
| Unpaired positive path | Covered in its closed block | Closed with its edge of $P$ |

**Table 2.** The two choices use the same private edges. The last row accounts for every edge of $P$ once in the right column.

Let $A_P$ consist of all the $B_i$ and the private edges of the pair hinges. In the partition of $A_P$ each open path comes from a negative occurrence and is covered by its pair hinge. In the partition of $A_P\cup P$ all open paths are positive. The paired ones are covered by the same hinges, and the remaining ones close by (20). No triangle $T_i$ from the signed representation is needed in either partition.

With $k_-$ negative occurrences there are $3k_-$ pairs. Thus $|A_P|=15k+39k_-\le54k$. Every private edge has a new endpoint, and all other endpoints are either new or in the certificate. By (17) the only vertices in $Z$ that can occur are endpoints of $P$. $\square$

**The cost of a negative occurrence.** How much does the choice of the signed representation affect the size of the piece? Sum (14) over the edges. Each positive triangle contributes three and each negative triangle subtracts three. Hence $|P|=3(k-2k_-)$. Substituting in the count above gives

$$
 |A_P|=5|P|+69k_-=\frac{69k-13|P|}{2}.
$$

For example, suppose the same triangle occurs once with each sign. Deleting both occurrences leaves (14) unchanged. If we build the piece from the shorter representation, we save two blocks of fifteen edges and three hinges of thirteen edges each. The saving is exactly $69$ edges, even if we choose different hinges throughout. More generally, (14) gives $|A_P|\le577558|P|$.

### 5.3. The permitted lattice

The two columns of Table 1 explain why the extra lattice condition in Paper B disappears here. Let $L_H$ be the integer span of the permitted triangle columns. Let $B(G)$ consist of the vectors $f\in\mathbb Z^E$ whose sum at each vertex is even and whose total sum is divisible by three.

**Corollary 5.4.** Under (2), for sufficiently small $\xi,\eta$ in terms of $\rho$ and sufficiently large $n$, we have $L_H=B(G)$. Every $f\in B(G)$ has a signed representation by permitted triangles of cost at most $184151\|f\|_1$.

**Proof.** Each permitted column belongs to $B(G)$. For the reverse inclusion, start with an ordinary triangle $abc$. Choose $x\ne c$ with $abx$ permitted. There are at least $(1/2-2\xi-\eta)n$ permitted choices before excluding $c$. Apply Lemma 5.2 with no exclusions. Write $\mathcal P_c,\mathcal P_x$ for the two columns of the chosen row in Table 1. Subtracting cancels all thirteen private edges and gives

$$
 [abc]=[abx]+\sum_{T\in\mathcal P_c}[T]-\sum_{T\in\mathcal P_x}[T].
$$

Thus a single ordinary column costs at most eleven permitted columns, six positive and five negative.

To apply the proof of Lemma 4.1 to an integer vector, take the five-edge walk for $e$ with coefficient $f_e$. The two-edge walks cancel modulo two because every incident sum is even. The parity correction costs at most $57\|f\|_1$. In (15) we now have $f=g+2U$, with $\|U\|_1\le86\|f\|_1$ and $3\mid\sum_e U_e$. The doubled-edge argument applies unchanged. Taking $\alpha=\rho/2$ as in (17) gives cost at most $16741\|f\|_1$ in ordinary triangles. Substitution multiplies this by at most eleven. By the triangle inequality, collecting the coefficients of each permitted triangle cannot increase the cost. $\square$

A signed representation may use a triangle repeatedly or with a negative coefficient. Proposition 1.2 needs a partition for each remainder, all with the same auxiliary edges. We now construct those edges.

## 6. One absorber for all divisible remainders

**Proof of Proposition 1.2.** We start with an ordinary triangle catalog in $K_n$. Its role is to decide which pieces to use for a given $R$. Some edges in the catalog may be absent from $G$. Even a catalog triangle present in $G$ may be forbidden.

Put $D_0=\lceil2n^{1-\zeta}\rceil$. Apply the refined omni-absorber theorem of Delcourt and Postle [9, Theorem 1.7] with $q=3,r=2$ to $X$ in the complete graph. For large $n$ the minimum degree $n-1$ meets the hypothesis, $D_0=o(n)$ and $\sqrt n\log n\le D_0$. We obtain a base $B_0$ disjoint from $X$ with $\Delta B_0=O(D_0)$ and a family $\mathcal C$ of ordinary triangles on $B_0\cup X$. Each edge occurs in at most a constant $M_0$ members of $\mathcal C$. For every divisible $R\subseteq X$ some subfamily partitions $B_0\cup R$. In particular,

$$
 3|\mathcal C|\le M_0(|B_0|+|X|)=O(nD_0). \tag{21}
$$

**Replacing base edges by paths.** Keep each edge of $X$. For every $uv\in B_0$, whether present in $G$ or not, choose in $G$ a path

$$
 u\,x_1\,x_2\,x_3\,v
$$

of length four. Use the same path every time $uv$ occurs. The paths must avoid $X$ and one another in edges. Within each catalog triangle the interiors must also avoid its three vertices and the interiors of its other paths.

To see that we can place them, stop using a vertex as an interior vertex once it has served $\lceil LD_0\rceil$ times. At most $3|B_0|/\lceil LD_0\rceil=O(n/L)$ vertices have reached this limit. The occupied edges, including $X$, have maximum degree at most

$$
 \Delta X+\Delta B_0+2\lceil LD_0\rceil=O(D_0).
$$

The three terms count reserve edges, path ends, and path interiors, respectively. For $uv$ the restrictions from triangles containing it exclude only $O(M_0)$ additional vertices. Choose $x_2$ first, then $x_1$ common to $u,x_2$ and $x_3$ common to $x_2,v$, avoiding previously chosen vertices of this path. Each common neighborhood has size at least $(1/2-2h)n$. Excluding neighbors along occupied edges costs $O(D_0)$ more choices. Take $L$ large and then $n$ large. All three choices are possible.

If a catalog triangle has $j$ edges in $B_0$, the replacement gives a simple cycle of length $3+3j$. Thus the possible lengths are

$$
 3,\quad 6,\quad 9,\quad 12.
$$

Figure 2 shows the four possibilities. In each case the cycle is divisible. Write $U$ for the union of $X$ and all the paths. We have $\Delta U=O(D_0)$. Each edge of $U$ belongs to at most $M_0$ indexed cycles, including those not chosen for a particular $R$. Consequently a vertex belongs to at most $M_0\Delta U/2$ cycles.

![Four possible cycle lengths after replacing the base edges](figures/cycles.png)

**Figure 2.** Schematic replacements in a catalog triangle. A dashed side is an edge of $X$ and stays in the cycle. Each solid path replaces a base edge and has three internal vertices. The numbers give the cycle lengths.

**Placing the pieces.** For each cycle $P$ in turn, apply Lemma 5.3. Protect every edge of $U$ as well as the private edges of earlier pieces. At this stage we must also protect vertices that occur frequently in certificates. Each cycle has at most twelve edges, so by Section 5.2 we may take $B_*=12\cdot577558$ as a bound on the number of private edges of one piece. Choose $C_*$ with $|\mathcal C|\le C_*nD_0$. Count a use at $v$ each time $v$ is an endpoint of a private edge of a piece whose cycle misses $v$, counting once per piece. Put $v$ in $Z$ after $\lceil L'D_0\rceil$ uses. At every stage

$$
 |Z|\le\frac{2B_*C_*nD_0}{\lceil L'D_0\rceil}\le hn
$$

for a suitable constant $L'$. A vertex of $Z$ may still have to occur on its own cycles. The last assertion of Lemma 5.3 prevents any further use off those cycles. Thus the graph $Q$ of protected edges satisfies

$$
 \Delta Q\le\Delta U+B_*\bigl(M_0\Delta U/2+\lceil L'D_0\rceil\bigr)
 =O(D_0)\le hn/2
$$

for large $n$. This verifies the hypotheses at the next step, starting with $Q=U$.

**Choosing the partition.** Take $A$ to consist of all the path edges and all the private edges, excluding $X$. The preceding degree estimate proves (5). Given a divisible $R\subseteq X$, choose a subfamily partitioning $B_0\cup R$. Each base edge belongs to exactly one selected triangle. Its path is the same in every triangle that contains the edge, so the selected cycles partition the path edges and $R$. On a chosen cycle use the partition of $A_P\cup P$. On every other cycle use the partition of $A_P$. Each private edge is used once in either case, even if two catalog entries share a path. This gives the required partition of $A\cup R$. $\square$

We record the order of the choices. First fix $\rho$, small enough for [1, Theorem 2.6] at $\rho/2$. Choose $\varepsilon,C_0,\ell,\kappa,C_2$ from Section 2 and $\gamma,c_0$ from Proposition 5.1. All the restrictions on $h$ hold if

$$
 0<h\le\min\left\{\frac1{4096},\frac{\varepsilon}4,
 \frac{\kappa}{4C_2},\frac{\rho^2}{10^9},\frac{\rho}{4096},
 \frac{c_0}{4096}\right\}.
$$

The bounds on the number of uses can then be fixed for this $h$. The choice of $h$ is independent of the exponents in the counting argument.

## 7. Exposing a uniform decomposition

**Proof of (3).** If $\mathcal D$ is empty there is nothing to prove. Otherwise let $F$ be a uniform member of $\mathcal D$. From the edge potentials in (8),

$$
 \sum_{T\in F}\log(n\mu_T)=\sum_e\lambda_e
 =\sum_{T\in H}\mu_T\log(n\mu_T).
$$

The first sum has $b$ terms and the last has mass $b$. Removing $b\log n$ gives

$$
 -\sum_{T\in F}\log\mu_T=S^*. \tag{22}
$$

In particular the left side is the same for every partition.

We use the priority exposure of [4, Section 3], following the entropy argument for Steiner triple systems of Linial and Luria [10]. Give the edges independent uniform priorities in $[0,1]$, independently of $F$. Read the edges in decreasing order of priority. If the current edge $uv$ belongs to a block already revealed, it costs no conditional entropy. Otherwise expose its block.

Just before we expose the block at $uv$, the candidates are the faces through $uv$ with all three edges uncovered. Let $W_{uv}$ be their total $\mu$-weight. Comparing the conditional distribution with $\mu_T/W_{uv}$ on these candidates bounds its entropy by the conditional expectation of $-\log\mu_T+\log W_{uv}$. By the chain rule and (22), it remains to sum the expected contributions of $\log W_{uv}$.

Fix the partition and give the current edge $uv$ priority $p$. It exposes its block $uvx$ with probability $p^2$. Consider another candidate $uvw$. The two edges $uw,vw$ belong to different blocks of the fixed partition, since a single block containing both would also contain $uv$. Neither block is $uvx$. All six priorities in these two blocks must fall below $p$ for $uvw$ to be available. These comparisons are independent of the two that made $uv$ expose its block. Given that $uv$ exposes its block, $uvx$ contributes $\mu_{uvx}$ with certainty. Each alternative contributes its weight with probability $p^6$. Since $\sum_{w\in L_{uv}}\mu_{uvw}=1$, the conditional mean of $W_{uv}$ is

$$
 \mu_{uvx}+p^6(1-\mu_{uvx})\le C_1/n+p^6.
$$

This calculation uses only linearity of expectation, since different alternatives may share priority tests.

By Jensen's inequality, with $c_n=\sqrt{C_1/n}$,

$$
 \log|\mathcal D|\le S^*+m I(c_n),\qquad
 I(c_n)=\int_0^1 p^2\log(p^6+c_n^2)\,dp .
$$

Substituting $u=p^3$ and integrating by parts gives

$$
 3I(c_n)=\int_0^1\log(u^2+c_n^2)\,du
 =\log(1+c_n^2)-2+2c_n\arctan(1/c_n)\le -2+\pi c_n.
$$

For the inequality, the function $x\mapsto2x\arctan x-\log(1+x^2)$ vanishes at zero and has derivative $2\arctan x$. Since $m\le n^2/2$, the error is at most $\pi m c_n/3=O_\rho(n^{3/2})$. Exponentiating gives (3). $\square$

## 8. The packing on the remaining edges

Now assume $E$ divisible. We shall complete a family of ordered packings of total probability at least one half. A packing is a family of permitted triangles with pairwise disjoint edge sets. Its order will matter only until we count the completions.

Choose the exponents in the following order. Take $2s<a<1/12$ and $s<\zeta<a/2$. Since $6a<1/2$, we can take $\delta,\beta>0$ small enough that

$$
 a<\chi<1/2-(5+\delta)a-\beta \tag{23}
$$

for some $\chi$. The load estimates will use $\chi>a$. To cover the edges left at the end we shall use $a>2\zeta$.

**Choosing the reserve.** Put each edge independently into $X$ with probability $n^{-\zeta}$. For each $uv\in E$, distinct choices of $w\in L_{uv}$ use disjoint pairs of edges $uw,vw$. The count of successful choices is binomial with mean at least $(7/16)n^{1-2\zeta}$. The expected degree in $X$ is at most $n^{1-\zeta}$ at every vertex. Chernoff bounds and a union bound over vertices and edges give a choice with

$$
 \Delta X\le2n^{1-\zeta},\qquad
 |\{w\in L_{uv}:uw,vw\in X\}|\ge n^{1-2\zeta}/4
 \quad(uv\in E). \tag{24}
$$

Fix this $X$ and take $A$ from Proposition 1.2. Let $J=G-(X\cup A)$ with its surviving faces. The deleted maximum degree is $O(n^{1-\zeta})$. Thus Lemma 3.1 applies to $J$, and (13) gives

$$
 S_J^*-2b_J\ge S^*-2b-O(n^{2-\zeta}\log n). \tag{25}
$$

Write $\psi$ for the maximizer on $J$. We have $b_J=\Theta(n^2)$, but $b_J$ need not be an integer.

### 8.1. Following the loads

After $i$ steps a face is available if all its edges are free. Write $Z_i$ for the sum of $\psi_T$ over the available faces. Choose an available $T$ with probability $\psi_T/Z_i$ and remove its three edges. Set

$$
 t=\lfloor b_J(1-n^{-a})\rfloor,\qquad m_i=b_J-i,\qquad
 \varphi_i=m_i/b_J,\qquad k_i=\varphi_i^2.
$$

There are $3m_i$ free edges. The two other edges of a candidate face suggest a remaining load of $k_i$ at a free edge. We give the estimates from [4, Section 4] to specify which properties of $J$ enter them.

**Lemma 8.1.** With probability at least $1/2$ for large $n$, the process reaches step $t$ and satisfies

$$
 Z_i=b_J\varphi_i^3(1+O(n^{-\chi}))\quad(0\le i<t),\qquad
 \Delta J_t=O(n^{1-a}), \tag{26}
$$

where $J_t$ is the graph of free edges after $t$ choices.

**Proof.** Let $d_e$ be the current sum of weights at a free edge $e$ and $y_e=d_e/k_i-1$. Freeze $y_e$ at its current value when $e$ is covered. Let $U_i$ be the maximum absolute deviation, including frozen values. Initially $U_0=0$. Stop at the first state with $U_i>\gamma_0$ or no available face, where $\gamma_0\in(0,1/2)$ is a small constant. In any active state, writing $\bar y$ for the mean over free edges, we have

$$
 3Z_i=\sum_{e\text{ free}} d_e=3m_i k_i(1+\bar y). \tag{27}
$$

**One step at a free edge.** All expectations in this calculation condition on the history through step $i$. Put $u=d_e$, $k=k_i$, $r_i=1/m_i$, $R_i=(1-r_i)^{-2}$ and $Q_e=u/Z_i$. For available triangles with edges $e,f,g$ write

$$
 \theta_e=\frac1u\sum_{T\ni e}\psi_T(y_f+y_g),\qquad
 w_e=\frac1u\sum_{T\ni e}\psi_T^2.
$$

Let $L_e$ be the load lost if $e$ survives, and set $L_e=0$ if $e$ is covered. A choice meeting $f$ or $g$ can cover $e$ only if it is $T$ itself. The same face $T$ is the only choice counted at both $f$ and $g$. Excluding it from each sum gives

$$
 \mathbb E_i L_e
 =\frac1{Z_i}\sum_{T\ni e}\psi_T(d_f+d_g-2\psi_T)
 =\frac{uk}{Z_i}(2+\theta_e-2w_e/k).
$$

On survival we divide the new load by $k/R_i$. On disappearance the increment is zero. Hence

$$
 \mathbb E_i\Delta y_e=(R_i-1)(1+y_e)(1-Q_e)-R_i\mathbb E_i L_e/k .
$$

Using (27) and $R_i-1=R_i(2r_i-r_i^2)$ cancels the first-order constant terms and gives

$$
 \frac{\mathbb E_i\Delta y_e}{R_i(1+y_e)}
 =\frac{r_i(2\bar y-\theta_e)}{1+\bar y}
  +\frac{2r_i w_e}{k(1+\bar y)}-r_i^2-(2r_i-r_i^2)Q_e.
$$

We have $|2\bar y-\theta_e|\le4U_i$, $w_e\le C_1/n$ and $Q_e=O(r_i)$. Choose $\gamma_0$ small enough and then $n$ large enough that $4R_i(1+\gamma_0)/(1-\gamma_0)\le4+\delta$ throughout. It follows that

$$
 |\mathbb E_i\Delta y_e|\le(4+\delta)U_i/m_i+
 O\left(\frac1{nm_i k_i}+\frac1{m_i^2}\right). \tag{28}
$$

**Accumulating the errors.** Each selected triangle destroys at most three candidates at a surviving $e$, since two edges determine at most one triangle. Thus $0\le L_e\le3C_1/n$ and $\mathbb E_i L_e^2\le(3C_1/n)\mathbb E_i L_e$. The conditional second moment of the increment is $O(m_i^{-2}+(nm_i k_i)^{-1})$. Indeed its absolute value on survival is $O(r_i+L_e/k_i)$ and $\mathbb E_i L_e=O(k_i/m_i)$. After stopping we set all increments to zero.

Subtract the conditional means to obtain martingale differences. Since $m_t\ge b_J n^{-a}$,

$$
 \sum_{i<t}m_i^{-2}=O(n^{-2+a}),\qquad
 \sum_{i<t}(nm_i k_i)^{-1}
 =\frac{b_J^2}n\sum_{i<t}m_i^{-3}=O(n^{-1+2a}).
$$

The predictable variance is $O(n^{-1+2a})$ and the jumps have the same bound, by $r_i+1/(nk_i)=O(n^{-1+2a})$. With $v_n=n^{-1/2+a+\beta}$, Freedman's inequality [11] bounds the probability that a martingale exceeds $v_n$ in absolute value at any time through $t$ by $2\exp(-\Omega(n^{2\beta}))$. Take the union over at most $n^2$ edges.

The sum of the remainders in (28) is $o(v_n)$. On the simultaneous event, for every $j\le t$,

$$
 U_j\le2v_n+(4+\delta)\sum_{i<j}U_i/m_i
 \le 2v_n\prod_{i<j}(1+(4+\delta)/m_i)
 =O(v_n n^{(4+\delta)a}).
$$

The second inequality follows by induction and the last estimate uses $\sum_{i<t}1/m_i\le a\log n+O(1)$. By (23) this is $o(n^{-\chi})$. The stopping condition cannot occur, since the bound also holds at the first stopped state and positive loads on free edges imply an available face. Equation (27) gives the first assertion of (26).

### 8.2. Following one vertex

Let $l_i$ count the free edges at a fixed vertex. Stop this calculation if $U_i>n^{-\chi}$ or the process stops. A choice through the vertex removes two of its edges, and summing their loads counts that choice twice. At an active step

$$
 \mathbb E_i(l_i-l_{i+1})
 =\frac{\sum_{e\text{ free at the vertex}}d_e}{Z_i}
 =\frac{l_i}{m_i}+O(n^{1-\chi}/m_i).
$$

The decrease is zero or two, so its conditional second moment is twice its mean. Subtracting the conditional means gives a stopped martingale with bounded jumps and predictable variance $O(n\log n)$. For $0<\omega<1/2-a$, another application of Freedman's inequality gives maximum absolute fluctuations at most $n^{1/2+\omega}$ at all vertices with probability tending to one.

On the load event the additional stop is never reached. The recursion for $l_i$ multiplies its previous value by $1-1/m_i=m_{i+1}/m_i$. Thus the initial value contributes $l_0m_t/b_J=O(n^{1-a})$. The drift errors contribute $O(n^{1-\chi}\log n)$. The centered increments have weights $m_t/m_{i+1}$ increasing to one. Summation by parts bounds their weighted sum in absolute value by twice the maximum absolute partial sum. Both errors are $o(n^{1-a})$. The two simultaneous events have probability tending to one, which gives the stated lower bound of $1/2$. $\square$

## 9. Completing and counting the packings

Call an ordered packing good if it reaches step $t$ with the bounds in (26). To complete it we first cover each edge of $J_t$ with two sides from $X$. The possible third vertices for distinct edges need not be disjoint.

**Lemma 9.1** [4, Lemma 5.1]. Suppose each edge of a graph of maximum degree $D>0$ has at least $K\ge32D$ choices of a permitted third vertex with both other sides in an edge-disjoint reserve. We can make all the choices without repeating a reserve edge.

**Proof.** Choose a third vertex independently and uniformly for each edge. Let $p_{ef}$ be the probability of a conflict between the choices for distinct edges $e,f$. Condition on choosing $w$ at $e=uv$. An edge $f$ sharing an endpoint with $e$ can conflict only by choosing $w$. There are at most $2D$ such edges. A disjoint $f$ can conflict only if it contains $w$ and chooses $u$ or $v$. There are at most $D$ such edges. Thus

$$
 \sum_{f\ne e}p_{ef}\le 2D/K+2D/K=4D/K .
$$

Use the asymmetric Lovász local lemma [12] with variables $2p_{ef}$ for the conflict events of positive probability. Events are neighbors if they share an edge choice. For the event indexed by $e,f$ the neighboring variables sum to at most $16D/K\le1/2$. The product of their complements is at least $1/2$, as required. $\square$

**Proof of (4).** By (24) we have at least $n^{1-2\zeta}/4$ choices per remaining edge. This exceeds $32\Delta J_t$ for large $n$ by (26) and $2\zeta<a$. Apply Lemma 9.1, taking no additional faces if $J_t$ is empty. Let $Y$ be the set of reserve edges used and put $R=X\setminus Y$. After deleting the packing and the covering triangles we are left with

$$
 A\cup R.
$$

Deleting triangles preserves divisibility. Also $A$ is divisible, since Proposition 1.2 partitions it when the remainder is empty. Since $A$ and $R$ are disjoint, $|R|=|A\cup R|-|A|$ is a multiple of three and $\deg_R(v)=\deg_{A\cup R}(v)-\deg_A(v)$ is even for every $v$. Thus $R$ is divisible and Proposition 1.2 partitions $A\cup R$.

**Recovering the packing.** Fix one completion for each good ordered packing. Given the resulting partition, retain just the faces with all three edges in $J$. These are exactly the faces of the packing, since each covering triangle uses two edges of $X$ and the last partition uses only edges of $A\cup X$. A partition can therefore receive at most $t!$ ordered packings.

For an ordered packing $\pi=(T_1,\ldots,T_t)$ write $P_\pi$ for its set of faces. Its probability satisfies

$$
 -\log\Pr(\pi)=-\sum_{T\in P_\pi}\log\psi_T+\sum_{i<t}\log Z_i. \tag{29}
$$

Let $\lambda^J$ be the potentials on $J$. Summing (8) over covered edges and comparing with the unit fractional loads gives the exact identity

$$
 -\sum_{T\in P_\pi}\log\psi_T-S_J^*
 =-(b_J-t)\log n+\sum_{e\in E(J_t)}\lambda^J_e.
$$

There are $3(b_J-t)=O(n^{2-a})$ free edges. Thus the first term on the right of (29) is $S_J^*+O(n^{2-a}\log n)$. For a good packing the other term is

$$
 t\log b_J+3\sum_{i<t}\log(1-i/b_J)+O(tn^{-\chi}).
$$

To evaluate the sum, compare the left rectangles with the integral of $\log(1-x)$ on $[0,t/b_J]$. The error in the sum is at most $|\log(1-t/b_J)|$. The integral from $t/b_J$ to one costs $O(n^{-a}\log n)$, and the full integral equals $-1$. Hence

$$
 \sum_{i<t}\log(1-i/b_J)=-b_J+O(n^{2-a}\log n).
$$

Stirling's formula gives

$$
 t\log b_J-\log(t!)=t+t\log(b_J/t)+O(\log n)=b_J+O(n^{2-a}).
$$

The three copies of the integral contribute $-3b_J$. Subtracting $\log(t!)$ from $t\log b_J$ contributes $b_J$ to leading order. We recover the correction of two per block from Section 7.

The good packings carry probability at least $1/2$. Dividing this mass by their largest probability and then by $t!$ gives

$$
 \begin{aligned}
 \log|\mathcal D|
 &\ge S_J^*-2b_J-O(n^{2-a}\log n)\\
 &\ge S^*-2b-O(n^{2-\zeta}\log n),
 \end{aligned}
$$

where the second line uses (25). Since $s<\zeta$, the last error is $O_{\rho,s}(n^{2-s})$. The upper bound (3) contributes only $O_\rho(n^{3/2})$ after taking logarithms. Since $s<1/24$ gives $3/2<2-s$, both errors fit in (4). $\square$

## Formalization

The Lean companion uses Lean 4.35.0-rc3 and Mathlib at revision `c55e6e786f49`. Its entry point is `PaperE.lean`. It covers Proposition 1.2 and both estimates in Theorem 1.1. It includes the fractional stability result used in Section 2, the ordered count of Proposition 5.1, and the complete-graph catalog used in Section 6. Their proofs appear in the companion. The formal correspondence gives the source and statement of each.

The two-sided estimate after (13) follows from `cut_sparse_deletion_normalized_entropy_stability` in `Cut.lean` (line 547), while `PaperE.lemma_3_2` states only the one-sided bound.

The formal statement of Theorem 1.1 fixes $\xi=\eta$ and the constant in (3) before choosing $s$. The constant in (4) may depend on $s$. For Corollary 5.4 the companion checks both the replacement by at most eleven columns and the cost bound for arbitrary integer vectors.

Lean built all 682 modules. The 72 declarations audited at the entry point depend only on `propext`, `Classical.choice`, and `Quot.sound`. The companion gives a Lean statement for each of the twelve numbered results. It also proves the two five-part examples in Section 1, constructs arbitrarily large common orders, and applies Theorem 1.1 to both families.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex, by OpenAI, was used to explore and check arguments, develop the Lean formalization, and prepare the manuscript. Claude, by Anthropic, and Gemini, by Google, were used to review the mathematical results and the manuscript.

The formal companion uses Lean and Mathlib. Finite computations checked the two partitions in the hinge construction on cycles of lengths 3, 6, 9, and 12.

The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.

## References

[1] M. Delcourt and L. Postle. *A proof of Nash–Williams' conjecture*. arXiv:2606.11178v1 (2026). <https://arxiv.org/abs/2606.11178v1>

[2] M. Delcourt, T. Lesgourgues, and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[3] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Paper A, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24611003>

[4] J. P. Traverso Gianini. *Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes*. Paper B, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24611007>

[5] M. Kwan, R. Safavi, and Y. Wang. *Counting perfect matchings in Dirac hypergraphs*. Combinatorica **46** (2026), article 5. <https://doi.org/10.1007/s00493-025-00194-8>

[6] J. P. Traverso Gianini. *Triangle decompositions I: Formalizing the Nash–Williams theorem in Lean*. Preprint 1.0 (2026), Appendix A. <https://doi.org/10.5281/zenodo.23428173>

[7] J. P. Traverso Gianini. *Lean sources for Triangle decompositions I*. Revision [2603197](https://github.com/jtraverso/nash-williams-lean/tree/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18), in particular [Configs](https://github.com/jtraverso/nash-williams-lean/blob/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18/Configs.lean#L221), [HingeCount](https://github.com/jtraverso/nash-williams-lean/blob/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18/HingeCount.lean), and [SignedCertificateHosts](https://github.com/jtraverso/nash-williams-lean/blob/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18/Case124/SignedCertificateHosts.lean).

[8] J. P. Traverso Gianini. *Triangle decompositions II: Robust absorption for typed triangles*. Preprint 1.0 (2026), Lemma SC. <https://doi.org/10.5281/zenodo.23502224>

[9] M. Delcourt and L. Postle. *Refined absorption: A new proof of the existence conjecture*. arXiv:2402.17855v1 (2024). <https://arxiv.org/abs/2402.17855v1>

[10] N. Linial and Z. Luria. *An upper bound on the number of Steiner triple systems*. Random Structures & Algorithms **43** (2013), 399–406. <https://doi.org/10.1002/rsa.20487>

[11] D. A. Freedman. *On tail probabilities for martingales*. Annals of Probability **3** (1975), 100–118. <https://doi.org/10.1214/aop/1176996452>

[12] N. Alon and J. H. Spencer. *The probabilistic method*. 4th ed., Wiley, 2016, Lemma 5.1.1.

[13] J. P. Traverso Gianini. *The exact Steiner triple system codegree threshold and stability of the Lee obstruction*. Paper C, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24788612>

[14] J. P. Traverso Gianini. *Sharp demand bounds for fractional triangle decompositions in dense simplicial complexes*. Paper D, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.25852581> · [Upper bound in the Lean companion](https://github.com/jtraverso/dense-triangle-decompositions/blob/paper-d-v1.0/preprints/DEMAND/05_formalization/lean/MixedGibbs.lean#L768).

[15] Q. Liu. *A sharp local criterion for fractional triangle decompositions*. Version 1.3.0 (2026). <https://doi.org/10.5281/zenodo.25820617>
