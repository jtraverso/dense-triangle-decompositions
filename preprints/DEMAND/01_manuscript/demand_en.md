# Sharp demand bounds for fractional triangle decompositions in dense simplicial complexes

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
[ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Paper D · Preprint 1.0 · December 31, 2026**  
DOI: <https://doi.org/10.5281/zenodo.25852581>  
[Series](https://github.com/jtraverso/dense-triangle-decompositions) · [Lean companion](https://github.com/jtraverso/dense-triangle-decompositions/tree/paper-d-v1.0/preprints/DEMAND/05_formalization)

## Abstract

Papers A and B of this series give existence and counting results for integral triangle decompositions. Paper C determines the codegree threshold for Steiner triple systems. We study how far the edge demands of a fractional decomposition can vary independently. Let $G$ be a graph of order $n$ and minimum degree at least $(1-x)n$. Suppose that at each edge at most $yn$ triangles of $G$ are forbidden. We seek nonnegative weights on the allowed triangles whose sum at each edge equals its demand. Write $\sigma=1-4x-3y$. For $\sigma>0$ we prove that every choice of demands in $[1-\sigma/3,1+\sigma/3]$ is feasible. The coefficient $1/3$ is best possible over all positive slacks. As $\sigma$ tends to zero, the largest universally valid radius is $(1/2+o(1))\sigma$. The two constants come from different cuts. For the second result we retain a fourth-order remainder in Liu's local criterion, recover three nearly equal classes from a dual price vector, and estimate the cost of the exceptional vertices. At fixed positive slack we also give a quadratic expansion of the change in maximum entropy when prescribed triangles cover $o(n)$ edges at each vertex.

MSC 2020: 05C70, 05C35, 05B07. Keywords: fractional triangle decompositions, edge demands, simplicial complexes, stability, maximum entropy.

## 1. Edge demands

A triangle meeting both sides of a cut uses two crossing edges and one internal edge. Thus the total demand across the cut can be at most twice the internal demand. In a complete graph a balanced cut allows an increase of about one third across the cut if we decrease the internal demands by the same amount. In a complete four-partite graph with equal parts, grouping the parts in pairs gives equality at unit demand. Adding a matching in each part creates a small amount of room. These two cuts give the sharp constants at opposite ends of the density range.

Let $G=(V,E)$ be a simple graph on $n\ge 1$ vertices. We specify a family $\mathcal F$ of triangles of $G$, called *faces*. For $ij\in E$ put
$$
 D_i=|N(i)|,\qquad L_{ij}=\{z:ijz\in\mathcal F\},\qquad q_{ij}=|L_{ij}|.
$$
Our hypotheses, for $x,y\ge0$, are
$$
 D_i\ge(1-x)n,\qquad
 |(N(i)\cap N(j))\setminus L_{ij}|\le yn,\qquad
 4x+3y+\sigma\le1. \tag{1}
$$
The first bound counts $i$ among its own nonneighbors. The second counts only missing faces whose three edges are present. A demand $b\in\mathbb R^E$ is *feasible* if there are weights $w_T\ge0$ such that
$$
 \sum_{T\in\mathcal F:\,e\subset T} w_T=b_e\qquad(e\in E).
$$
For $0<\sigma<1$ let $R^*(\sigma)$ be the supremum of the radii $r\ge0$ for which every demand with $\|b-\mathbf1\|_\infty\le r$ is feasible in every finite complex for which there exist $x,y\ge0$ satisfying (1). The perturbations on different edges may have opposite signs. The pair $(x,y)$ may depend on the complex.

**Theorem 1.1 (all positive slacks).** For $0<\sigma<1$ we have the following bounds. The entire closed box given by the lower bound is feasible at every order.
$$
 \max\{\sigma/3,r_0(\sigma)\}\le R^*(\sigma)\le 1/3,\qquad
 r_0(\sigma)=\frac{174\sigma}{500+201\sigma}.
$$
The second term in the maximum is larger for $0<\sigma<22/201$, and the terms agree at $22/201$. The optimal common linear coefficient satisfies
$$
 \inf_{0<\sigma<1}\frac{R^*(\sigma)}{\sigma}
 =\lim_{\sigma\uparrow1}\frac{R^*(\sigma)}{\sigma}=\frac13.
$$

The box also gives a way to control the entropy maximizer. Perturbing each demand slightly in the direction of its edge potential changes the dual pairing by a multiple of the absolute sum of the potentials. Feasible weights for the two opposite perturbations bound that sum. Proposition 8.1 turns the average estimate into a bound on every potential throughout the strict density region, for demands in a fixed smaller box of radius $\rho<r_0(\sigma)$.

**Theorem 1.2 (small slack).** We have
$$
 \lim_{\sigma\downarrow0}\frac{R^*(\sigma)}{\sigma}=\frac12.
$$

Theorem 1.2 gives a uniform statement in $n$. For each $0<c<1/2$, a single $\sigma_0(c)>0$ works for every order and every split of the deficiency between edges and faces. For $0<\sigma\le\sigma_0(c)$ the entire closed box of radius $c\sigma$ is feasible. We give a sufficient choice of $\sigma_0(c)$ from the finite proof in the companion (see [Formalization](#formalization)). For numerical estimates at a given slack, Theorem 1.1 is generally more useful. These two limits leave open the exact dependence on $\sigma$ in the interior.

### 1.1. Relation to earlier work

For unit demands, Delcourt, Lesgourgues, and Postle [1, Theorem 1.4] proved fractional decomposability at sufficiently large orders in the region $x/0.21+y/0.27\le 1$. In Section 5.1 they proposed the larger region $4x+3y\le1$. On the complete skeleton, Lee's tripartite construction [4], as stated in [1, Proposition 4.2], gives the lower bound $2/3$ for the fractional Steiner triple system threshold. Liu [2] proved a local criterion for unit demands that gives feasibility throughout $4x+3y\le1$ by inclusion and exclusion. We use his optimization on the edges and his scalar inequality. The three-copy formulation in the formal proof follows the tripartite approach of Liu [3]. In Lemma 2.1 we keep the edge demands $b_e$ in the vertex sums. We also retain the unused edge capacity and the face excess in (6), which will control near equality. Corollary 2.2 records the unit-demand consequences, including the fractional threshold $2/3$. Liu [2, version 1.3.0] also treats nonattainment at the endpoint and gives finite-order bounds.

This is Paper D in the series on triangle decompositions and combinatorial enumeration. In the strict region $x/(137/637)+y/(137/500)<1$, with fixed slack and sufficiently large order, Paper A [6] characterizes integral decomposability by membership in the triangle lattice and bounds its index in the divisibility lattice by two. Paper B [7] counts the decompositions there in terms of the maximum fractional entropy. Paper C [8] treats the integral problem on the complete graph and proves the exact codegree threshold $\lfloor3n/4\rfloor-1$ for all sufficiently large orders $n\equiv1,3\pmod6$. In Section 8 we return to the entropy maximizer of Paper B. We compute the change in the fractional optimum caused by prescribing a packing. Estimating the corresponding change in the integral count is a separate problem.

### 1.2. Prices and the two cuts

A *price* is a function $\phi:E\to\mathbb R$ satisfying $\phi(T):=\sum_{e\subset T}\phi_e\ge0$ for every face. Call the negative edges red and the remaining edges blue. Write
$$
 P=\sum_{e\ \mathrm{red}}|\phi_e|,\quad B=\sum_{e\ \mathrm{blue}}\phi_e,\quad
 \Delta=B-P,\quad W=B+P.
$$
Unless we specify an order, we count each edge once. By finite-dimensional cone duality, $b$ is feasible precisely when $\sum_e b_e\phi_e\ge0$ for every price. For fixed $\phi$ the minimum over the box is $\Delta-rW$, attained by increasing the red demands and decreasing the blue ones. Thus the box is feasible precisely when
$$
 \Delta\ge rW\qquad\text{for every price.} \tag{2}
$$

For a cut take $\phi=-1$ across it and $\phi=2$ inside each side. The price of a triangle is zero or six. In $K_{2m}$ with all faces allowed, the balanced cut therefore requires
$$
 m^2(1+r)\le 2m(m-1)(1-r).
$$
Taking $2/m\le1-\sigma$ makes (1) hold with $x=1/(2m)$ and $y=0$. We get $r\le(m-2)/(3m-2)<1/3$.

For the second cut, take four parts of size $2m$, all edges between parts, and a perfect matching in each part. Again allow every triangle. Each vertex has degree $6m+1$, so the slack is $1/(2m)$. Group the parts in pairs. Each vertex has $4m$ crossing edges and $2m+1$ internal edges. Consequently
$$
 4m(1+r)\le2(2m+1)(1-r),\qquad r\le\frac1{4m+1}.
$$
With $m=\lfloor1/(2\sigma)\rfloor$ this gives $R^*(\sigma)\le\sigma/(2-3\sigma)$ for $0<\sigma\le1/2$. Dividing by $\sigma$ and letting $\sigma\downarrow0$ gives $\limsup_{\sigma\downarrow0}R^*(\sigma)/\sigma\le1/2$, the upper estimate in Theorem 1.2.

The lower estimates have different proofs. For Theorem 1.1 we give extra demand to red edges, limit the amount at each vertex, and pay for the resulting loss by a second count of faces. For Theorem 1.2 we study a price close to equality in (2). Its negative edges would have to approximate a balanced complete tripartite graph. We then charge each exceptional vertex for the faces it can supply to the three large classes.

## 2. The local inequality and its remainder

Put $q=1-2x-y$ and $d_i=D_i-(1-x)n$. Inclusion and exclusion give
$$
 q_{ij}\ge D_i+D_j-(1+y)n\ge qn+d_i+d_j,\qquad
 3q_{ij}\ge2D_i+\sigma n+d_i+3d_j. \tag{3}
$$
In particular $q\ge(1+\sigma)/2$.

**Lemma 2.1 (weighted local inequality).** Suppose $b_e\ge1$ on every edge and $2\sum_{e\ni i}b_e\le3q_{ij}$ at both ends of every edge $ij$. Then $b$ is feasible.

*Proof.* Fix a price with $P>0$. Following Liu [2], choose $X_e\ge0$ to maximize
$$
 -\sum_e\phi_e X_e-\frac14\sum_i a_i^4,\qquad a_i=\sum_{e\ni i}X_e .
$$
The quartic term dominates at infinity. A small positive weight on a red edge gives positive value. The one-sided derivative at each coordinate gives
$$
 l_i=a_i^3,\qquad s_{ij}=l_i+l_j+\phi_{ij}\ge0,\qquad X_{ij}s_{ij}=0.
$$
Call $ij$ *active* if $X_{ij}>0$. Every active edge is red. Set
$$
 m_{ij}=X_{ij}(a_i^2+a_j^2),\qquad
 Y=\sum_{ij\in E}m_{ij}=\sum_i l_i>0.
$$
For a face $T$ put $H_T=\sum_{i\in T}l_i$ and
$$
 \omega_T=\frac{3\sum_{e\subset T}m_e}{4H_T},\qquad
 \Omega_e=\sum_{T\supset e}\omega_T ,
$$
taking $\omega_T=0$ when $H_T=0$.

We need $\Omega_{iz}\le1$ only when $s_{iz}>0$. In that case $X_{iz}=0$. The contribution at $iz$ through an active edge $ij$ is
$$
 X_{ij}\,\frac{3(a^2+b^2)}{4(a^3+b^3+c^3)},\qquad
 (a,b,c)=(a_i,a_j,a_z).
$$
When $a+c>0$, choose $\alpha,\beta>0$ by
$$
 \alpha^3+3a^2\alpha=2(a^3+c^3)=\beta^3+3c^2\beta.
$$
Subtracting the coefficient of $X_{ij}$ from $1/(2\alpha)$ gives exactly
$$
 \frac{(b-\alpha)^2(2b+\alpha)}{4\alpha(a^3+b^3+c^3)}. \tag{4}
$$
The sum of the contributions through $i$ is thus at most $a/(2\alpha)$. The analogous bound through $z$ is $c/(2\beta)$. If $a=c=0$ both contributions vanish.

Write $p=a/\alpha$, $p'=c/\beta$ and $F(t)=2t^3/(1+3t^2)$. Then $F(p)+F(p')=1$. Both arguments belong to $[0,2]$ since $F$ is increasing and $F(2)>1$. Direct subtraction gives
$$
 F(2-p)-F(p')=\frac{3(p-1)^4}{(1+3p^2)(1+3(2-p)^2)}.
$$
The denominator is $16-12(p-1)^2+9(p-1)^4\le16$ on this interval and $0\le F'\le1$. Hence
$$
 2-p-p'\ge\frac3{16}(p-1)^4,\qquad \Omega_{iz}\le(p+p')/2\le1. \tag{5}
$$
Finally, $\sum_{e\subset T}s_e=2H_T+\phi(T)$. Summing first over edges and then over faces gives
$$
 \begin{aligned}
 \sum_e b_e s_e
 &\ge\sum_e\Omega_e s_e
 \ge\frac32\sum_{ij}q_{ij}m_{ij}\\
 &\ge\sum_{ij}X_{ij}\left(a_i^2\sum_{e\ni i}b_e+
                                 a_j^2\sum_{e\ni j}b_e\right)
 =\sum_i l_i\sum_{e\ni i}b_e .
 \end{aligned}
$$
The difference of the outer terms is $\sum_e b_e\phi_e$. This proves the lemma by duality. $\square$

**Corollary 2.2.** Unit demands are feasible under (1) with $\sigma=0$. The fractional Steiner triple system threshold in the right-limit convention of [1] is $2/3$.

*Proof.* For the first assertion use (3). For the second, take the actual shadow, whose edges are precisely the pairs in at least one face. If its minimum degree is at least $(1-\varepsilon)(n-1)$ and each such pair belongs to at least $(2/3+\eta)(n-2)$ faces, then $3q_{ij}\ge 2(n-1)$ for sufficiently large $n$ at fixed $\eta>0$. Lemma 2.1 applies even before we let $\varepsilon$ decrease to zero. The complete-shadow examples of Lee [4] in the form of [1, Proposition 4.2] give the reverse bound. $\square$

For later use set $b_e=1$ in the calculation, retaining the nonnegative terms. By (3),
$$
 \Delta\ \ge\ \sum_e(1-\Omega_e)s_e+\sum_T\omega_T\phi(T)
       +\frac{\sigma nY}{2}+\frac12\sum_i l_i d_i . \tag{6}
$$
The first term measures how much of the edge allowance was left unused in (4) and (5). The second vanishes on faces with zero total price.

## 3. Demand on a red star

For the rest of the proof of Theorems 1.1 and 1.2 we increase $y$, if necessary, so that $4x+3y+\sigma=1$. Write
$$
 A=1+y,\qquad D=x+y,\qquad \tau_0=A/2,\qquad
 q=A-2D=(1+\sigma+y)/2 .
$$
Let $R_i$ be the red degree of $i$ and $r_i=R_i/n$. Every common red neighbor of the ends of a red edge gives a forbidden triangle. It follows that
$$
 r_i+r_j\le A\qquad(ij\text{ red}). \tag{7}
$$

**Lemma 3.1.** For $t\ge \tau_0$ define the loss at a red edge and the total loss by
$$
 \ell_{ij}=\left(1-\frac{t}{\max(r_i,r_j)}\right)_+,\qquad
 \mathcal L=\sum_{ij\ \mathrm{red}}|\phi_{ij}|\ell_{ij}.
$$
Then $\Delta\ge \sigma(P-\mathcal L)/(2t)$. If $0\le\eta<1$ and
$$
 (1-r)(r-t)\le\eta r(r-D)\qquad(t<r\le1), \tag{8}
$$
the box of radius $\sigma(1-\eta)/(4t+\sigma(1+\eta))$ is feasible.

*Proof.* Put $g_{ij}=1-\ell_{ij}$ on red edges and zero elsewhere. At $i$ with $r_i\le t$, the sum of $g$ is at most $tn$. When $r_i>t$, all red neighbors have red degree less than $tn$ by (7), so that every term is $t/r_i$. Thus $b_e=1+\sigma g_e/(2t)$ satisfies Lemma 2.1 by (3). Taking its inner product with $\phi$ proves the first assertion.

Let $U=\{i:r_i>t\}$ and let $P_i$ be the red mass at $i$. No red edge has both ends in $U$. For each red $ij$ at $i\in U$, at least $(r_i-D)n$ red neighbors $v$ of $i$ give a face $ijv$. Each blue $jv$ so obtained pays at least $|\phi_{ij}|+|\phi_{iv}|$. Summing over unordered pairs of red neighbors gives
$$
 (r_i-D)nP_i\le B.
$$
Also $|U|\le(1-r_i)n$, since $U$ avoids the red neighborhood of $i$. By (8),
$$
 |U|(1-t/r_i)P_i\le\eta B .
$$
Each red edge with positive loss has exactly one end in $U$. Hence for $U\ne\varnothing$, averaging over $i\in U$ gives
$$
 \mathcal L=\sum_{i\in U}(1-t/r_i)P_i\le\eta B.
$$
If $U=\varnothing$ then $\mathcal L=0$. Now $2t(B-P)\ge\sigma(P-\eta B)$. Substituting $2B=W+\Delta$ and $2P=W-\Delta$ gives the stated radius. $\square$

Two choices will be useful. With $t=2/3$ and $D\le1/3$ we may take $\eta=9/125$. Indeed, after multiplication by 375 the required difference is $402r^2-634r+250$, whose minimum is positive. This gives the auxiliary radius
$$
 r_0(\sigma)=\frac{174\sigma}{500+201\sigma}. \tag{9}
$$
This proves the $r_0$ part of Theorem 1.1. In fact
$$
 r_0(\sigma)-\sigma/3=\frac{\sigma(22-201\sigma)}{3(500+201\sigma)}.
$$
We shall use the strict interior of this box in Section 8.

**Lemma 3.2.** If $0<\sigma\le53/250$, then the box of radius $\sigma/3$ is feasible.

*Proof.* Use $t=\tau_0$ and $\eta=(1-2y-\sigma)/(3+\sigma)$. The numerator is $4x+y$. The radius in Lemma 3.1 is now $\sigma/3$. To prove (8), put $J=3+\sigma$ and $g=1-2y-\sigma$. The quadratic in $r$ has positive leading coefficient, so it suffices that
$$
 4\tau_0(J+g)J-\big((1+\tau_0)J+gD\big)^2\ge0.
$$
On writing $b=4x$ and $s=\sigma$, the left side multiplied by 1296 is
$$
 \begin{aligned}
 &704-2720s-2724s^2-440s^3-4s^4\\
 &\quad+b(2320+1500s-312s^2-52s^3)
 -b^2(1113+726s+177s^2)\\
 &\quad-b^3(44+52s)-4b^4 .
 \end{aligned}
$$
The first line is positive at $s=53/250$ and decreases up to that point. Replacing $b^2,b^3,b^4$ by $b$ in the negative terms and dropping $1500sb$ leaves a positive coefficient of $b$ even at $s=53/250$. $\square$

## 4. Counting faces at the two ends of a red edge

We now prove Theorem 1.1 for $1/5\le\sigma<1$. Together with Lemma 3.2 this covers the full range. The estimate $\mathcal L\le\eta B$ charges every large star against the entire blue mass. In this range we need to know which blue edges pay for a particular red edge.

Use $t=\tau_0$ in Lemma 3.1 and set
$$
 H_\sigma=\frac{3+\sigma}{3-\sigma},\qquad
 \lambda=1-\frac{2A}{3-\sigma}=\frac{4x+y}{3-\sigma}.
$$
A failure of (2) at $r=\sigma/3$ would mean $B<H_\sigma P$. Since $\Delta\ge\sigma(P-\mathcal L)/A$, it would also imply
$$
 \mathcal L>\lambda P. \tag{10}
$$

### 4.1. A second use of the face inequalities

Give a face with just one red edge $ij$ coefficient $1/(2nv)$, where $u=r_i\le v=r_j$. For a face with two red edges and blue edge $ab$, use coefficient $(1/r_a+1/r_b)/(2n)$. A face with no red edge gets zero.

A blue edge $ab$ pays at most $1/(2nr_a)$ through $a$ for each red neighbor of $a$ that completes a face. If $r_a=0$ there is no such charge. The total through $a$ is at most $1/2$ and the same holds through $b$. Multiplying $\phi(T)\ge0$ by the face coefficients and summing yields
$$
 B\ge\sum_{ij\ \mathrm{red}}|\phi_{ij}|F_{ij},
$$
where $F_{ij}$ is the sum of the coefficients at $ij$.

Fix $ij$ as above. Of the vertices in $L_{ij}$, let $Un$ be red neighbors of $i$ and $Vn$ red neighbors of $j$. The sets are disjoint. Write $S$ for their union and $M=U+V$. At most $xn$ nonneighbors of the other endpoint and $yn$ missing faces are lost on either side. Thus $U\ge(u-D)_+$ and $V\ge(v-D)_+$. Separating the faces with one and two red edges gives
$$
 \begin{aligned}
 2F_{ij}
 &=\frac{q_{ij}/n-U-V}{v}+\frac Uv+\frac Vu+\frac1n\sum_{k\in S}\frac1{r_k}\\
 &=\frac{q_{ij}}{nv}+V\left(\frac1u-\frac1v\right)+\frac1n\sum_{k\in S}\frac1{r_k}.
 \end{aligned} \tag{11}
$$

**Lemma 4.1.** The union of the two sets satisfies
$$
 \frac1n\sum_{k\in S}\frac1{r_k}\ge\frac{(1+\sqrt{M+y})^2}{A}-2 .
$$

*Proof.* If every $r_k\le A/2$ on $S$, the lower bound $2M/A$ suffices, since the difference multiplied by $A$ is $(1-\sqrt{M+y})^2$. Otherwise let $\xi>A/2$ be the maximum on $S$. A vertex attaining it has at least $(M+\xi-1)n$ red neighbors in $S$. Each has red degree at most $(A-\xi)n$ by (7). Since $1/(A-\xi)>1/\xi$, even a negative lower bound on their number gives
$$
 \frac1n\sum_{k\in S}\frac1{r_k}
 \ge\frac{M+\xi-1}{A-\xi}+\frac{1-\xi}{\xi}
 =\frac{M+y}{A-\xi}+\frac1\xi-2 .
$$
Cauchy's inequality gives the result. $\square$

### 4.2. Compensation for the loss

We claim that
$$
 F_{ij}\ge H_\sigma+k(\ell_{ij}-\lambda), \tag{12}
$$
where $k$ is $1$, $4/5$, or $0$ on the successive intervals in Table 1. This compensates for the loss in (10) after summation with the actual prices.

Put $a=\max(u,D)$, $b=\max(v,D)$ and $z=\sqrt{a+b-2D+y}$. Then $y\le z^2\le M+y$ and $z^2\le1$. For the last bound use (7) when $u\ge D$, the identity $z^2=v-x$ when $u<D\le v$, and $z^2=y$ otherwise. By (11) and Lemma 4.1,
$$
 \begin{aligned}
 2F_{ij}
 &\ge\frac qb+(b-D)\left(\frac1a-\frac1b\right)+\frac{(1+z)^2}A-2\\
 &=\frac{1-x}{b}+\frac{z^2+x}{a}+\frac{(1+z)^2}A-4 .
 \end{aligned} \tag{13}
$$
Indeed, if $v<D$ the second term on the first line vanishes. Otherwise $b=v$ and replacing $u$ by $a$ only decreases the nonnegative difference of reciprocals. The equality uses $q+D=1-x$ and $a+b-D=z^2+x$.

When $z\le1/5$, $v\le z^2+D\le1/25+4/15<1/2$, so that $\ell_{ij}=0$. Now $q\ge(1+\sigma)/2$ and $D=(1-\sigma+y)/4\le(1-\sigma+z^2)/4$. In particular $v\le(1-\sigma+5z^2)/4$. By (11),
$$
 2F_{ij}\ge q/v\ge\frac{2(1+\sigma)}{1-\sigma+5z^2}\ge2H_\sigma .
$$
The last comparison reduces to $4\sigma\ge(15+5\sigma)z^2$, which follows from $z^2\le1/25$ and $\sigma\ge1/5$.

For $1/5\le z\le1$, the loss is the larger of zero and $1-A/(2b)$. For each $j=0,1$ define
$$
 f=1-x+jkA,\qquad g=z^2+x,\qquad K=4+2H_\sigma+2k(j-\lambda).
$$
Moving the reciprocal term from the loss to the left in (13) gives $f/b+g/a$. By Cauchy's inequality and $a+b=z^2+2x+y$, it therefore suffices to check
$$
 \frac{(\sqrt f+\sqrt g)^2}{z^2+2x+y}+\frac{(1+z)^2}A\ge K . \tag{14}
$$

### 4.3. A rational certificate

The following details specify a finite check of (14). With $J=(3-\sigma)A$, put
$$
 H=J\left[(z^2+2x+y)\left(K-\frac{(1+z)^2}A\right)-f-g\right],
 \qquad G=4J^2fg-H^2 .
$$
Since $J>0$, either $H\le0$ or $G\ge0$ suffices. We substitute $x=(1-\sigma)t/4$ and $y=(1-\sigma)(1-t)/3$. In each row of Table 1 the initial box is the indicated interval for $\sigma$ times $[0,1]$ for $t$ and $[1/5,1]$ for $z$.

The degree in $t$ depends on $k$. To see this, clear the denominators before expanding. With $B_0=3-\sigma$ we have
$$
 \begin{aligned}
 N&=B_0 K=4B_0+2(3+\sigma)+2k(jB_0-4x-y),\\
 H&=(z^2+2x+y)\big(AN-B_0(1+z)^2\big)-B_0 A(f+g).
 \end{aligned}
$$
Only $(z^2+2x+y)AN$ contributes a cubic term. The three linear coefficients are $(1-\sigma)/6$, $-(1-\sigma)/3$, and $-4k(1-\sigma)/3$. Since $4J^2fg$ has degree at most four in $t$, we obtain
$$
 [t^3]H=\frac{2k(1-\sigma)^3}{27},\qquad
 [t^6]G=-\frac{4k^2(1-\sigma)^6}{729}.
$$

Table 1. Bisections certifying (14). The last two columns count leaves and rational coefficients.

| $\sigma$ | $k$ | $j$ | Tree | Leaves | Coefficients |
|:--|--:|--:|:--|--:|--:|
| $[1/5,3/10]$ | $1$ | $0$ | `wtwt0w0222w22` | 7 | 2,229 |
| $[1/5,3/10]$ | $1$ | $1$ | `2` | 1 | 441 |
| $[3/10,14/25]$ | $4/5$ | $0$ | `w22` | 2 | 882 |
| $[3/10,14/25]$ | $4/5$ | $1$ | `twwtw022222` | 6 | 2,217 |
| $[14/25,1]$ | $0$ | $0$ | `wwh2whw12122w2w22` | 9 | 2,325 |
| Total | | | | 25 | 8,094 |

Read each tree from left to right. The letters $\mathtt h,\mathtt t,\mathtt w$ bisect the current $\sigma,t,z$ interval, respectively. The lower child precedes the upper child. A digit ends a branch. Digits $0,1,2$ select $y-z^2,-H,G$. In the order $(\sigma,t,z)$ the degree bounds are $(1,1,2)$ for the first polynomial, $(3,3,4)$ and $(6,6,8)$ for the other two when $k\ne0$. For $k=0$ the latter bounds reduce to $(3,2,4)$ and $(6,4,8)$. At digit 0 we require strict positivity, which excludes the box. At either other digit we require nonnegativity.

For reproducibility, rescale each leaf affinely to $[0,1]^3$. If its selected polynomial has ordinary coefficients $c_\alpha$ and degree bounds $d$, the numbers to check are
$$
 B_i=\sum_{\alpha\le i}c_\alpha
 \prod_{\nu=1}^3\frac{\binom{i_\nu}{\alpha_\nu}}{\binom{d_\nu}{\alpha_\nu}}
 \qquad(0\le i\le d).
$$
These are the coefficients in the product Bernstein basis, whose elements are nonnegative and sum to one. For example, $\mathtt{w22}$ requires two tests of $G$, split at $z=3/5$, each with $7\cdot7\cdot9=441$ coefficients. The first four rows have three exclusions and thirteen tests of $G$. The last row has two tests of $-H$ and seven of $G$. Thus the number of coefficients is
$$
 3\cdot12+13\cdot441+2\cdot60+7\cdot315=8{,}094 .
$$
All have the required signs. Direct expansion and rational interpolation give identical coefficients. The Lean proof checks the same subdivision using polynomial arithmetic. It replaces a coordinate in $[a,b]$ by $(a+bu)/(1+u)$ for $u\ge0$ and clears positive denominators. The upper endpoints follow by continuity. This calculation uses the full cubic term in $H$. When $k=0$ the two choices of $j$ coincide. This proves (14) and hence (12).

*Proof of Theorem 1.1.* Lemma 3.2 covers the first interval. On the remaining interval, (10) and (12) would give $B\ge H_\sigma P+k(\mathcal L-\lambda P)\ge H_\sigma P$, a contradiction. This proves the $\sigma/3$ bound. Taking the larger of this radius and (9) proves the assertion about the closed box. The complete-graph cut in Section 1.2 now gives both the limit and the infimum. $\square$

## 5. Near equality in the local inequality

*Proof of Theorem 1.2, lower bound.* Suppose that for some fixed $0<c<1/2$ there is a sequence with $\sigma\downarrow0$ and $\Delta<c\sigma W$. We take subsequences whenever a bounded scalar must converge. All little-oh estimates in Sections 5–7 refer to this sequence. We keep $x,y,q$ for the varying parameters and use bars for their limits.

Rescale $\phi$ so that $Y=n$. Indeed multiplying $X$ by a positive scalar and $\phi$ by its cube preserves optimality. Since $-\phi_{ij}\le l_i+l_j$, we have $P\le nY$ and $W=2P+\Delta$. Combining these with (6) gives
$$
 \Delta=O(\sigma n^2),\qquad
 \frac{P}{n^2}\ge\frac1{4c}-o(1)>\frac12,\qquad
 \sum_i l_i d_i=o(n^2). \tag{15}
$$
Our first task is to remove the weights $l_i$ from the last estimate.

### 5.1. Comparing the ends of an active edge

For each active $ij$ let $U=\max(a_i,a_j)$ and $\gamma_{ij}=|a_i-a_j|/U$. For any two vertices write $\kappa_{iz}=|l_i-l_z|/(l_i+l_z)$, with value zero when both levels vanish. We claim
$$
 \sum_{ij\ \mathrm{active}} X_{ij}U^2\gamma_{ij}^4=o(n),\qquad
 \sum_{iz\in E}s_{iz}\kappa_{iz}^4=o(n^2). \tag{16}
$$

For the first assertion consider a face $ijz$ with $ij$ active, using $a,b,c'$ for the three $a$-values in that order. At edge $iz$ allocate half the unused amount $1-(p+p')/2$ in (5) to endpoint $i$. Distribute this half among its incident active edges in proportion to $X_{ij}/a$. Together with (4), the unused amount per unit $X_{ij}$ is at least
$$
 \frac{2-p-p'}{4a}+
 \frac{(b-\alpha)^2(2b+\alpha)}{4\alpha H_{ijz}}
 \ \ge\ \frac{\gamma_{ij}^4}{864U}. \tag{17}
$$
To see this, write $\gamma=\gamma_{ij}$. If $|p-1|\ge2\gamma/5$, (5) suffices. Otherwise $p>3/5$, $\alpha\le5U/3$ and $|\alpha-a|\le2\gamma U/3$. Hence $|b-\alpha|\ge\gamma U/3$ and $H_{ijz}=b^3+(\alpha^3+3a^2\alpha)/2\le6U^3$. The second term alone is at least $\gamma^2/(216U)$.

We multiply (17) by $X_{ij}s_{iz}$ and use the corresponding estimate at $jz$. Terms with zero slack contribute zero. Since $s_{ij}=0$,
$$
 s_{iz}+s_{jz}=2H_{ijz}+\phi(ijz)\ge2U^3.
$$
There are at least $n/2$ choices of $z$. At a fixed edge the allocation uses each endpoint allowance at most once in total, because $\sum_j X_{ij}=a_i$. This proves the first assertion of (16) by (6). For the second, $F(p)=l_i/(l_i+l_z)$ and $F(1)=1/2$, so $\kappa_{iz}\le2|p-1|$. Apply (5) directly to $(1-\Omega_{iz})s_{iz}$.

Choose an active edge with probability $m_{ij}/n$, then orient it uniformly. The marginal at $i$ is $f_i/n$ where $f_i=\tfrac12\sum_j m_{ij}$. Orienting instead with probabilities proportional to $a_i^2,a_j^2$ would give marginal $l_i/n$. In fact
$$
 \sum_i|f_i-l_i|
 \le\sum_{ij}X_{ij}|a_i^2-a_j^2|
 \le2\sum_{ij}X_{ij}U^2\gamma_{ij}=o(n),
$$
by Hölder's inequality, (16), and $\sum X_{ij}U^2\le n$. As every active edge is red, (7) now gives
$$
 P\le\sum_i l_iR_i
 =\frac12\sum_{ij}m_{ij}(R_i+R_j)+o(n^2)
 \le\frac{1+y}{2}n^2+o(n^2).
$$
By (15), $\bar y>0$ and $\bar q=(1+\bar y)/2>1/2$. This strict inequality is what makes the following intersection argument possible.

### 5.2. A common level

For each fixed $\varepsilon>0$, the active edges with $\gamma_{ij}\ge\varepsilon$ have total $m$-mass $o(n)$. On the others $\kappa_{ij}\le3\varepsilon$. If $ijz$ is a face and $\kappa_{iz}\ge4\varepsilon$, then $\kappa_{jz}\ge\varepsilon$ by the triangle inequality for $\kappa$ (on positive levels this follows from the addition formula for $\tanh$ applied to half the log ratio). Moreover
$$
 m_{ij}\le X_{ij}\left(\frac{s_{iz}}{a_i}+\frac{s_{jz}}{a_j}\right).
$$
Indeed $s_{iz}+s_{jz}\ge2U^3$ and $a_i,a_j\le U$. Summation uses each separated slack with coefficient at most two. By (16) the total mass of these choices of $ij,z$ is $o(n^2)$.

Thus we can choose $\delta\downarrow0$ slowly enough that, for $A_i=\{z:\kappa_{iz}<\delta\}$,
$$
 \sum_i l_i(qn-|A_i|)_+=o(n^2). \tag{18}
$$
Here we used $q_{ij}\ge qn$ and replaced the active marginal $f_i$ by $l_i$. The vertices with positive level and $|A_i|>n/2$ carry mass $n-o(n)$. Any two such sets intersect, so all these levels agree up to a factor $1+o(1)$. They are bounded since each is comparable to the levels on more than half the vertices. To conclude that the common level tends to one we must still rule out a positive proportion of vertices with very small levels.

### 5.3. Vertices with little active mass

For a vertex $z$ let $L_z=\sum_{u\in N(z)}s_{zu}$. We first show that $L_z$ is bounded below by a positive multiple of $n$, uniformly in $z$. If $u\in N(z)$, at least $R_u-Dn$ red neighbors $v$ of $u$ form a face with $zu$. On each such face $s_{zu}+s_{zv}\ge l_u$, by $\phi_{uv}<0$. Summing first over $v$ and then over $u\in N(z)$ gives
$$
 \sum_{u\in N(z)}l_u(R_u-Dn)\le2nL_z .
$$
In the double sum each $s_{zu}$ occurs for at most $n$ choices of $v$, and each $s_{zv}$ for at most $n$ choices of $u$. For the nonneighbors we use $R_u\le(1-x)n+d_u$ and $(1-x)-D=q$. For $v\in A_u$ we have $(1-\delta)l_u\le(1+\delta)l_v$. Thus, even if $l_u$ is large,
$$
 |A_u|l_u\le\sum_{v\in A_u}l_v+\delta |A_u|l_u+\delta\sum_{v\in A_u}l_v
 \le n+\delta n l_u+\delta n .
$$
Adding $l_u(qn-|A_u|)_+$ bounds $qn l_u$. After summing over the nonneighbors, the two terms containing $\delta$ contribute at most $\delta n^2+\delta xn^2=o(n^2)$. There are at most $xn$ nonneighbors. By (15) and (18), adding the two estimates gives
$$
 P\le\sum_u l_uR_u\le(2x+y)n^2+2nL_z+o(n^2).
$$
Since $2x+y\le1/2$, (15) proves the lower bound on $L_z$.

Fix a small $\theta>0$. Edges joining levels at most $\theta$ to levels above $3\theta$ have total slack $o(n^2)$ by (16). For the edges $I$ with both levels at most $3\theta$, use (6) to write
$$
 \sum_{e\in I}s_e\le \Delta+
 \sum_{T:\,\exists e\in I,\ e\subset T}\omega_T(2H_T+\phi(T)).
$$
The price part is at most $\Delta$. Each edge of a triangle in this sum has at least one endpoint of level at most $3\theta$. The total $m$-mass of such edges is at most $2\sum_{l_i\le3\theta}f_i\le6\theta n+o(n)$. Each occurs in at most $n$ faces and $2H_T\omega_T=\tfrac32\sum_{e\subset T}m_e$. Hence $\sum_{e\in I}s_e=O(\theta n^2)+o(n^2)$. The lower bound on $L_z$ implies that at most $O(\theta n)+o(n)$ vertices have level at most $\theta$. Outside the common level set of Section 5.2, the number with level above $\theta$ is $o(n)/\theta$. Letting $\theta$ tend to zero yields
$$
 \sum_i|l_i-1|=o(n),\qquad \sum_i d_i=o(n^2). \tag{19}
$$
The second conclusion follows from $0\le d_i\le n$ and (15).

## 6. Recovering the three classes

Let $m=\lim P/n^2$ and $r=\lim n^{-2}\sum_i R_i$ along a subsequence. A book in the red graph consists of red triangles sharing an edge. Its size is at most $yn$ by (1). By (15), (19), and Edwards's book bound as stated by Bollobás and Nikiforov [5, Corollary 2],
$$
 \frac12<m\le r\le\frac13+\bar y . \tag{20}
$$
Indeed a graph with more than $n^2/4$ edges has a book of size at least $2|E|/n-n/3$. In particular $\bar y>1/6$. We have $\bar q=2(1-\bar x)/3\le2/3$.

### 6.1. Pairing the rows

On present edges define
$$
 h_{uv}=\min(1,s_{uv}/6),\qquad g_{uv}=\min(h_{uv},1-h_{uv}).
$$
Set both entries to zero on absent pairs, including the diagonal. Write $S_u=n^{-1}\sum_z h_{uz}$ and $\rho(u,v)=n^{-1}\sum_z|g_{uz}-g_{vz}|$. If $(u,v)$ is an oriented active edge with the distribution of Section 5.1 and $z$ is independently uniform, then
$$
 \mathbb E\,|h_{uz}+h_{vz}-\mathbf1_{\{uvz\in\mathcal F\}}|=o(1). \tag{21}
$$
Indeed, the mean of the untruncated entries over ordered pairs, zero off the graph, is $(1-\bar x)/3+o(1)=\bar q/2+o(1)$ by (15) and (19). On a face, $s_{uz}+s_{vz}\ge2(l_u+l_v+l_z)$. Truncation leaves the sum of the two entries at least $\min(1,(l_u+l_v+l_z)/3)$. Each marginal is within $o(1)$ in total variation of the uniform distribution. Thus the expected shortfall on faces is $o(1)$. The expected sum of the two bounded entries is at most $\bar q+o(1)$, and the probability of a face is at least $q$. This proves (21). It also proves that truncation costs $o(1)$ in mean. In particular
$$
 \frac1{n^2}\sum_{uv\ \text{present, ordered}}
 \left|\frac{\phi_{uv}}2-(3h_{uv}-1)\right|=o(1). \tag{22}
$$

To keep track of common nonneighbors, put $b_{uv}=|V\setminus(N(u)\cup N(v))|$. The exact intersection formula improves the first bound in (3) to $q_{uv}\ge qn+d_u+d_v+b_{uv}$. In the derivation of (6), the two orientations of an active edge then contribute an additional
$$
 \tfrac32 X_{uv}(a_u^2+a_v^2)b_{uv}=\tfrac32 m_{uv} b_{uv}.
$$
Thus $\mathbb E\,b_{uv}/n\le 2\Delta/(3n^2)=o(1)$ under the active distribution. The same calculation with the full surplus $q_{uv}-qn$ gives
$$
 \frac32\sum_{uv}m_{uv}(q_{uv}-qn)
 \le\Delta+\sum_i l_i d_i-\sigma n^2/2=o(n^2).
$$
Indeed $\sum_i l_i D_i=(1-x)n^2+\sum_i l_i d_i$ and $3q-2(1-x)=\sigma$. Both surpluses are nonnegative. Markov's inequality now gives $q_{uv}=(\bar q+o(1))n$ and $b_{uv}=o(n)$ for a typical active edge. By (21),
$$
 S_u+S_v=\bar q+o(1),\qquad \rho(u,v)=o(1). \tag{23}
$$
The second estimate holds because the map $h\mapsto\min(h,1-h)$ identifies complementary values. For any present pair $ij$ with typical levels and $h_{ij}=o(1)$, the face inequality with the term $h_{ij}$ subtracted similarly gives
$$
 S_i+S_j\ge\bar q-o(1).
 \quad\text{If }S_i+S_j=\bar q+o(1),\quad \rho(i,j)=o(1). \tag{24}
$$
In the equality case we recover (21) averaged over $z$ for this particular pair.

### 6.2. A rectangle with a small entry

For independent uniform vertices $i,j$, any $\eta_n\to0$ and any fixed $\varepsilon>0$, we claim
$$
 \Pr(g_{ij}\le\eta_n,\ \rho(i,j)>\varepsilon)=o(1). \tag{25}
$$
This includes missing pairs, to which (24) does not apply.

Choose two independent active pairs $(u,v),(z,w)$. The law of their first endpoints is within $o(1)$ in total variation of two independent uniform vertices. We use four simultaneous estimates.

1. All four levels are $1+o(1)$, by (19) and the marginal estimate.
2. Both pairs satisfy (23), including the two row-distance bounds.
3. Each of the four row and column sums of the rectangle between the pairs differs by $o(1)$ from its face indicator. For each sum we apply (21) to one pair and a single endpoint of the independent pair.
4. No row or column contains two nonedges. For example, conditional on $(u,v)$, the probability that $z$ is a common nonneighbor is at most $b_{uv}/n+o(1)$. The other three cases have the same bound in expectation.

For the first three estimates choose a common tolerance tending to zero slowly enough that each failure probability tends to zero. A union bound gives probability $1-o(1)$ for the intersection. If (25) failed, the event $g_{uz}\le\eta_n$ and $\rho(u,z)>\varepsilon$ would intersect this set along a subsequence. Choose one such rectangle at each index. Pass to a further subsequence fixing all binary presence and face indicators and making the four entries converge in $[0,1]$.

One limiting entry is zero or one. Since every row and column sums to zero or one, all four entries are binary. There is a diagonal of two *present* zeros. If two entries equal one, the other diagonal is present because both rows give faces. If just one entry equals one, the two adjacent zeros lie in its row and column, both giving faces. If all entries vanish, the missing pairs form a matching.

![The two circled pairs are present and have limiting entry zero. Rows and columns may be interchanged. On the right, each cross denotes a possible nonedge, recorded as zero in the matrix.](figures/rectangle.png)

Apply (24) to the two present zeros on that diagonal. Their two sums of row means are each at least $\bar q-o(1)$ and together are $2\bar q+o(1)$ by (23). Hence equality holds asymptotically in both applications. By the triangle inequality and (23), $\rho(u,z)=o(1)$, proving (25).

### 6.3. The smallest group of rows

For a typical $u$, at least $(1-\bar q-o(1))n$ vertices $z$ have both $g_{uz}=o(1)$ and $\rho(u,z)=o(1)$. Indeed the nonface columns of a typical active pair have both entries small except for $o(n)$ columns by (21). Apply (25) and transfer the marginal to uniform vertices. We specify the order in which the two tolerances are chosen. First take $\eta_n\downarrow0$ so slowly that the probability of a nonface column with $g_{uz}>\eta_n$ is $o(1)$, by (21). By (25), for each integer $k\ge1$ the probability of $g_{uz}\le\eta_n$ but $\rho(u,z)>1/k$ tends to zero. Choose increasing sequence indices $N_k$ beyond which this probability is below $1/k^2$. For indices from $N_k$ to $N_{k+1}-1$ we use the distance tolerance $1/k$. The index here counts the terms of the sequence, independently of the vertex count.

The expected fraction of bad columns at an active pair is now $o(1)$. Markov's inequality, with threshold the square root of that expectation, leaves $o(1)$ exceptional probability. Each remaining pair has $(1-\bar q+o(1))n$ nonface columns. A first endpoint of any such pair has at least $(1-\bar q-o(1))n$ columns meeting both bounds. Transferring this vertex property to the uniform law discards only $o(n)$ vertices. Removing their columns costs another $o(n)$ per row.

Choose a maximal set of typical centers separated by more than twice the tolerance for $\rho$. The balls of one tolerance are disjoint and each has relative size at least $1-\bar q-o(1)\ge1/3-o(1)$. There are at most three centers. Their doubled balls cover the typical vertices. Passing to a subsequence, merge centers whose distances tend to zero and assign each typical vertex to a covering center. Each resulting group has diameter $o(1)$ and limiting mass at least $1-\bar q$. Different groups stay a positive distance apart.

On each product of two groups the entries of $g$ differ in mean absolute value by $o(1)$ from a constant. Indeed replacing first the row and then the column by independent copies in the respective groups costs at most the diameters divided by the opposite group masses. On a diagonal block the limiting constant is zero by the abundance of small entries just proved. Off the diagonal it is positive by (25). Active pairs stay in a single group with probability $1-o(1)$ by (23).

Suppose there are at least two groups. Let $A_0$ be a smallest one, of limiting mass $b\in[1-\bar q,1/2]$. For a typical $u\in A_0$ the fraction of all vertices $z$ with $uz$ present and $h_{uz}=o(1)$ is at least
$$
 1-2S_u-\bar x-o(1). \tag{26}
$$
To see this, keep $u$ fixed and sample an active pair $(z,w)$. The conditional form of (21) holds for all but $o(n)$ choices of $u$. The two entries have expected sum $2S_u+o(1)$, so with probability at least $1-2S_u-o(1)$ both are small. Passing to the marginal of $z$ and subtracting the nonneighbors proves (26). All but $o(n)$ of these vertices lie in $A_0$.

If a positive fraction of this group had $S_u\le\bar q/2-\varepsilon$, choose a typical such $u$. By (26) it has at least $(\bar q/2-o(1))n$ small present neighbors in $A_0$, since $1-\bar q-\bar x=\bar q/2$. By (24) almost all have $S_z\ge\bar q/2+\varepsilon/2$. Such vertices have total mass at most $b/2+o(1)$, since an active pair in the group cannot have two such ends by (23). This contradicts $\bar q>b$. Thus low values are negligible, and (23) excludes high values as well.

Now two typical vertices in $A_0$ have a common typical small present neighbor there, since each has at least $(\bar q/2-o(1))n$ choices. Both pairs attain equality in (24). Outside $A_0$ their sums with the common neighbor are close to one in mean, because the limiting off-diagonal entries of $g$ are positive. Subtracting shows that the original two $h$-rows agree in mean outside $A_0$. For an active pair in $A_0$ they are also complementary there by (21). Consequently $h=1/2+o(1)$ in mean between $A_0$ and its complement.

On present pairs $(1-3h)_+\le1-h$, with a loss of $1/2$ at $h=1/2$. Counting the two orders of a crossing pair, (22) yields
$$
 m\le1-\bar x-\bar q/2-b(1-b)
 =\bar q-b(1-b)\le\bar q^2\le4/9 .
$$
This contradicts (20).

### 6.4. The remaining group

There is just one group, so the mean of $g$ tends to zero. Equation (22) puts $\phi/2$ within mean error $o(1)$ of $-1$ on red edges and $2$ on blue edges. Indeed a sign disagreement with the nearer limiting value costs at least one unit of error. Since the mean price tends to zero, $r=2(1-\bar x)/3=\bar q$. Substituting $\bar q=(1+\bar y)/2$ into (20) forces $\bar y=1/3$ and $\bar x=0$.

The red degrees now equal $(2/3+o(1))n$ at almost every vertex. To check this, sum (7) over red edges to obtain $\sum_i R_i^2\le An\sum_i R_i/2$ and use $r=2/3$. Choose a red edge $ab$ with both degrees typical. Their red neighborhoods intersect in $(1/3+o(1))n$ vertices by inclusion and exclusion and the book bound. Write $N_R$ for red neighborhoods. The three sets
$$
 V\setminus N_R(a),\qquad N_R(a)\setminus N_R(b),\qquad
 N_R(a)\cap N_R(b)
$$
all have size $(1/3+o(1))n$. For a typical red neighbor $v$ of $a$, the union $N_R(a)\cup N_R(v)$ misses $o(n)$ vertices by the same calculation. Thus almost all pairs from the first set to the other two are red. Applying this argument at $b$ covers the pairs between the last two sets. The total red density leaves only $o(n^2)$ red edges inside the three sets. We have recovered a partition for which $\phi/2$ is within total error $o(n^2)$ of the price $2$ inside and $-1$ across.

## 7. The cost of changing the tripartite price

The approximation in Section 6.4 has no prescribed rate. An error $o(n^2)$ could still exceed $\sigma n^2$. In this section we bound the error and the slack in the same inequality.

**Lemma 7.1.** Suppose $x,\sigma\to0$ and a price is within $o(n^2)$ in absolute sum on present edges of a three-class price $\psi$, equal to $2$ inside and $-1$ across, with each class of size $n/3+o(n)$. Then
$$
 \liminf \frac{\Delta}{\sigma W}\ge\frac34 .
$$

*Proof.* We will apply this lemma to the price $\phi/2$ of Section 6.4. Within this proof denote the price under consideration by $p$. Minimize its absolute error on present edges over all three-class partitions and all positive multiples of their model prices. A minimum exists since the initial error is $o(n^2)$ and the absolute mass of every model is bounded above and below by positive multiples of $n^2$. Competitive scales stay bounded away from zero and infinity. A changed sign costs a fixed amount in the sum of the two errors. Thus only $o(n^2)$ pairs change sign, the minimizing scale tends to one, and the sum of squares of the new class proportions tends to $1/3$. The three classes remain asymptotically balanced. Divide $p$ by the optimal scale.

In this section we divide vertex, unordered pair, and triple sums by $n,n^2,n^3$, respectively, unless otherwise indicated. Write
$$
 d_{uv}=p_{uv}-\psi_{uv},\quad \mathcal E=n^{-2}\sum_{uv\in E}|d_{uv}|,\quad
 u_0=\mathcal E+x+\sigma,\quad \omega=u_0^{1/10}.
$$
Write $\Delta_0=n^{-2}\sum p_{uv}$ and $W_0=n^{-2}\sum|p_{uv}|$. The aim is an error $o(u_0)$ that can be absorbed at the end.

### 7.1. The ordinary vertices

In the full partition a triple meeting all three classes has model sum $-3$. If all three pairs are present with errors at most $1/2$ in absolute value, the triple is forbidden. Absent pairs and pairs of larger error have mass $O(u_0)$. Summing over bases between two classes shows that the third class has mass at most $y+O(u_0)$, since the bases have mass bounded away from zero. The three masses therefore equal $1/3+O(u_0)$. At the same bases the third class has used all but $O(u_0)$ of the total missing-face allowance in triple units. Each triple meeting exactly two classes has two crossing bases. Consequently such triples that fail to be faces also have mass $O(u_0)$, including repetitions since $1/n\le x$.

Remove to $S$ the vertices whose incident absolute error exceeds $\omega n$. Its mass $e$ is at most $2\mathcal E/\omega\le2\omega^9$. Call the remaining vertices the core. Its class masses $a_1,a_2,a_3$ are $1/3+O(e+u_0)$. Each present core edge belongs to at least $n/4$ faces in the core meeting exactly two classes, for all sufficiently large indices. Indeed the two eligible classes have combined mass $2/3+o(1)$, and we lose at most $2x+y$ to nonedges and forbidden faces. On such a face the three errors sum to a nonnegative number. Summing over the third vertices and using both row bounds gives $d_{ij}\ge-8\omega$.

Put $\zeta=48\omega$ and $f_{ij}=\min(d_{ij},\zeta)$ on core edges, zero on other core pairs. Let $H_{\mathrm{exc}}$ be the mass of the discarded excess $(d_{ij}-\zeta)_+$ on core edges. On every two-class core face the three $f$-values still have nonnegative sum, since one capped entry dominates two possible deficits.

For $i\ne j$ take independent uniform $v,v'$ in core class $i$ and $z$ in core class $j$. Put
$$
 G_{ij}=f_{vv'}+f_{vz}+f_{v'z},\qquad A_0=\sum_{i\ne j}\mathbb E|G_{ij}|.
$$
The negative parts have total expectation $O(\zeta u_0)=o(u_0)$ by the full-partition count above. In $\sum_{i\ne j}\mathbb E G_{ij}$ each within-class mean occurs twice and each between-class mean four times. Their absolute means are $O(\mathcal E)$. Replacing the class proportions by $1/3$ thus gives
$$
 n^{-2}\sum_{\text{core edges}}d_{ij}=A_0/36+H_{\mathrm{exc}}+o(u_0). \tag{27}
$$

We also need an absolute estimate after rescaling. Replace $z$ by an independent $z'$ in $G_{ij}$ and put $h(v)=f_{vz}-f_{vz'}$. Then $\mathbb E|h(v)+h(v')|\le2A_0$. For a third independent $v''$ use
$$
 2h(v)=(h(v)+h(v'))+(h(v)+h(v''))-(h(v')+h(v'')).
$$
It follows that $\mathbb E|h(v)|\le3A_0$. Interchanging classes as well shows that each crossing block is within mean error $O(A_0)$ of its mean $b_{ij}$. The equation for $G_{ij}$ puts the corresponding internal block within $O(A_0)$ of $-2b_{ij}$. Comparing the two choices of $j$ shows that all crossing means agree up to $O(A_0)$. Consequently $f$ differs from $\beta\psi$ by total normalized error $O(A_0)$ for $\beta=-b_{12}=O(\mathcal E)$. We shall compare the minimizing scale with $1+\beta$.

### 7.2. One exceptional vertex

For $z\in S$ give each of its core neighbors mass $3/n$ in this subsection only. Let $w_v=p_{zv}$, $W_z=\int w_v$, $U_z=\int|w_v|$. Let $D_z$ be the least integral of $|w_v-\psi_i(v)|$ over the three profiles $\psi_i(v)=3\mathbf1_{\{v\text{ in class }i\}}-1$. Let $C_z$ count unordered pairs of these neighbors in different classes forming a face with $z$, each with weight $9/n^2$. For $\delta=\omega^2$ and some absolute $c_0>0$ we prove
$$
 \begin{aligned}
 W_z&\ge\tfrac32(C_z-2)-O(\delta)(1+U_z),\\
 W_z&\ge c_0D_z-O(\delta)(1+U_z).
 \end{aligned} \tag{28}
$$
The first bound pays for extra faces. The second pays for the error in assigning $z$ to a class.

Discard temporarily the core neighbors whose row error exceeds $\delta^2 n$. Their mass is $O(\mathcal E/\delta^2)=O(\delta)$. In the link of $z$ keep only pairs of remaining vertices with $|d_{ij}|\le\delta$. Each retained vertex loses at most another $3\delta$ in neighbor mass from this restriction. By (3) its retained degree is at least $2-O(\delta)$ and its degree to other classes at least $1-O(\delta)$. Each class has mass $1+O(\delta)$ and the count $C_z$ changes by $O(\delta)$.

Increase the retained prices by $\delta$. On retained link edges the shifted prices sum to at least one across classes and at least $-2$ within a class. Even for a discarded vertex the original negative part is $O(1+U_z)$. Indeed it has a positive constant mass of link neighbors with core pair price of absolute value at most three, by the original row bound $\omega n$ and (3). Summing the face inequalities over those neighbors proves the assertion. Thus discarded negative mass and the shift cost $O(\delta)(1+U_z)$. Discarded positive mass may be restored at the end, since it increases the distance to a bounded profile by at most that mass plus $O(\delta)$.

Let $m_0$ be the least shifted price, $\ell$ the mass below $1/2$, and $W'$ the shifted sum. Put $R=K_1\delta$, with $K_1$ large enough that the retained mass lies in $[3-R,3+R]$, each class has mass at most $1+R$, and each retained degree is at least $2-R$. The minimum has at least $1-2R$ units of neighbors in other classes. We have $|m_0|\le K_2(1+U_z)$ by the negative-part bound and the mass of the retained set. In particular every error of size $O(R)(1+|m_0|)$ is $O(\delta)(1+U_z)$. Denote the latter scale by $\xi=\delta(1+U_z)$.

If $m_0\ge1/2$, then $W'\ge(3-R)/2$. Otherwise at least $1-2R$ units of high mass have value at least $1-m_0$. Thus $\ell\le2+3R$ and
$$
 \begin{aligned}
 W'&\ge m_0\ell+\tfrac12(3-R-\ell)+(1-2R)(1/2-m_0)\\
 &\ge 2-\ell/2+m_0(\ell-1)-O(\xi).
 \end{aligned}
$$
For $\ell\le1$ this gives $W'\ge3/2-O(\xi)$. For $\ell\ge1$ and $m_0<-1$, at least $(\ell-1-2R)_+$ units of low mass are neighbors of the minimum, since at most $1+2R$ units of retained mass are outside its neighborhood. They have value at least $-2-m_0$ instead of $m_0$. Adding the improvement $2(-1-m_0)_+(\ell-1-2R)_+$ gives
$$
 W'\ge\tfrac32(2-\ell)+|1+m_0|(\ell-1)-O(\xi)
 \qquad (1\le\ell\le2+3R). \tag{29}
$$
No two low vertices from different classes form a retained link edge. Concentrating the low mass into classes of capacity $1+R$ minimizes its crossing pairs, since this maximizes the sum of squares of its three class masses. At least $(\ell-1)_+-O(R)$ units of crossing pairs are therefore lost. It follows that $C_z\le3-(\ell-1)_++O(\delta)$. For $\ell\le1$ we use the bound $3/2-O(\xi)$, and for $\ell\ge1$ we use (29). This proves the first inequality of (28) after restoring discarded vertices.

For the second, take $E'=W'+K\delta(1+U_z)$ with $K$ large enough to dominate the preceding errors. Choose $K$ also large enough to absorb the possible negative term $\tfrac32(2-\ell)\ge-9R/2$. If $E'$ is small then $\ell>1$, since $W'\ge3/2-O(\xi)$ for $\ell\le1$. Now (29) first gives $2-\ell\le 2E'/3$. Combining this with $\ell\le2+3R$ bounds $\ell-1$ away from zero, so (29) forces $\ell=2+O(E'+\delta)$ and $m_0=-1+O(E'+\delta)$. At least $1-O(\delta)$ units of high mass have value at least $2-O(E'+\delta)$. Since the sum is at most $E'$, the total distance to two on the high vertices and to $-1$ on the low vertices is $O(E'+\delta)$. Every class containing a low vertex has only $O(E'+\delta)$ high mass, as that vertex needs at least $1-O(\delta)$ high mass outside its class. Thus one class contains almost all high vertices, giving the required profile.

If $E'$ is bounded away from zero, the distance to any profile is $O(E')$. For $m_0\ge-1$ this follows by bounding the negative mass directly. For $m_0<-1$ the minimum has one unit of neighbors of value at least $1-m_0$ and another of value at least $-2-m_0$, up to the same errors. The remaining mass has value at least $m_0$. Hence $W'\ge-1-m_0-O(\delta)(1+U_z)$, controlling the negative mass again. Restoring discarded prices proves (28).

### 7.3. Counting extensions of crossing pairs

For a crossing core pair $ij$ give a missing edge charge $Q_{ij}=1$ and a present edge charge
$$
 Q_{ij}=\min\left(1,\frac{(d_{ij}-\zeta)_+}{3-3\zeta}\right).
$$
Write $T_{ab}$ for the sum of charges between core classes of masses $a,b$, divided by $n^2$, and $T$ for the sum over the three class pairs. If $b_0$ is the normalized number of missing crossing core edges, then
$$
 T\le b_0+H_{\mathrm{exc}}/(3-3\zeta)=O(u_0). \tag{30}
$$
Every transversal core face has total charge at least one, since its errors sum to at least three.

For a crossing pair $ij$ and a third vertex $v$ let $M_{ij}(v)=1-Q_{ij}$ if $ijv$ is a graph triangle but not a face, and zero otherwise. The sum over $v$ is at most $(1-Q_{ij})yn$. In a transversal triple we have $3\le3\sum Q+\sum M$, with the sums over its three bases. A missing pair or a face gives the bound by the first term alone. In a forbidden triangle $\sum M=3-\sum Q$. For $z\in S$ we have instead
$$
 1\le Q_{ij}+M_{ij}(z)+\mathbf1_{\{ijz\in\mathcal F\}}
 +\mathbf1_{\{iz\notin E\}}+\mathbf1_{\{jz\notin E\}} .
$$
The third class and $S$ are disjoint. We add the two counts before spending the allowance $(1-Q_{ij})yn$. With $(a,b,d)$ running cyclically over the three core masses and $\int_S$ denoting $n^{-1}\sum_{z\in S}$, this gives
$$
 \sum_\mathrm{cyc} ab(d+e-y)
 \le\sum_\mathrm{cyc}(3d+e-y)T_{ab}+\frac19\int_S C_z+2ex.
$$
The last term bounds missing arms at $S$ by the degree hypothesis. In the left sum replacing $ab$ by $1/9$ costs $O((e+u_0)^2)=o(u_0)$. Also $3d+e-y=2/3+o(1)$ and $\sum_\mathrm{cyc}(d+e-y)=\sigma+4x+2e$. Hence
$$
 \sigma+4x\le6T+\int_S(C_z-2)+o(u_0). \tag{31}
$$

### 7.4. Balancing the errors

The complete core model, with half weight on each diagonal entry, has sum $\sum a_i^2-\sum_{i<j}a_i a_j\ge0$. At most $x$ units of ordered incidences are missing, including the diagonal. A missing crossing pair saves two of these incidences and removes a price $-1$. Let $b_{\mathrm{in}}$ be the mass of missing internal core pairs, with each diagonal pair counted at half weight. Then $2b_{\mathrm{in}}+2b_0\le x$. Deleting these pairs lowers the sum by $2b_{\mathrm{in}}-b_0\le x-3b_0$, leaving at least $-x+3b_0$.

Let $F_0$ be the normalized absolute error on edges inside $S$. Every such edge extends to a positive constant mass of core vertices by (3). Averaging the face inequality over these extensions bounds its negative part by $O(U_z+U_{z'})$. Since $\int_S U_z=O(e+\mathcal E)$, the negative mass within $S$ is $O(e(e+\mathcal E))=o(u_0)$. The signed contribution from these edges is $F_0+o(u_0)$.

For the absolute error, compare the minimizing model with the following single competitor. Keep every core vertex in place, use scale $1+\beta$ from Section 7.1, and assign each $z\in S$ to a class attaining $D_z$. This is a positive scale since $\beta=O(\mathcal E)$. On core edges,
$$
 n^{-2}\sum |d_{ij}-\beta\psi_{ij}|
 \le n^{-2}\sum|f_{ij}-\beta\psi_{ij}|+H_{\mathrm{exc}}\le O(A_0)+H_{\mathrm{exc}}.
$$
On edges joining $S$ to the core, the assignment at scale one costs exactly $\tfrac13\int_S D_z$, as the star integral gives mass $3/n$ to each neighbor. Rescaling changes that cost by at most $2e|\beta|=o(u_0)$. On edges within $S$, the triangle inequality bounds the new error by $F_0+O(e^2)$, since only the bounded model values change. The minimum $\mathcal E$ is at most the sum of these three costs. For the signed sum we use the original partition and (27) instead. Thus

$$
 \begin{aligned}
 \mathcal E&\le O(A_0)+H_{\mathrm{exc}}+F_0+\tfrac13\int_S D_z+o(u_0),\\
 \Delta_0&\ge-x+3b_0+A_0/36+H_{\mathrm{exc}}+F_0+\tfrac13\int_S W_z-o(u_0).
 \end{aligned} \tag{32}
$$
Fix $1/4<\lambda<1/2$. Combine the inequalities in (28) with weights $2\lambda$ and $1-2\lambda$. The integrated error is $O(\delta(e+\mathcal E))=o(u_0)$. Using (31) and then (30) yields
$$
 \begin{aligned}
 \Delta_0\ge{}&\lambda\sigma+(4\lambda-1)x+(3-6\lambda)b_0+A_0/36\\
 &+\left(1-\frac{2\lambda}{1-\zeta}\right)H_{\mathrm{exc}}+F_0+
 \frac{c_0(1-2\lambda)}3\int_S D_z-o(u_0).
 \end{aligned}
$$
For fixed $\lambda$ the first line of (32) now gives $\Delta_0\ge\lambda\sigma+c_\lambda(x+\mathcal E)-o(u_0)$ for some $c_\lambda>0$. As $u_0=x+\mathcal E+\sigma$, this absorbs the error even when $\mathcal E$ is larger than $\sigma$. First take the lower limit and then let $\lambda\uparrow1/2$. Since $W_0\to2/3$, the lemma follows. $\square$

*Conclusion of the proof of Theorem 1.2.* The price recovered in Section 6.4 satisfies Lemma 7.1 after division by two, which leaves $\Delta/W$ unchanged. Its lower bound $3/4$ contradicts $\Delta/(\sigma W)<c<1/2$. The four-part construction in Section 1.2 supplies the reverse inequality. $\square$

## 8. Entropy after a prescription

Let $C=(G,\mathcal F)$ and let $A$ be its edge-by-face incidence matrix. We use natural logarithms and put
$$
 S^*(C,b)=\max_{Aw=b,\ w\ge0}-\sum_T w_T\log w_T,\qquad
 \Phi(C)=S^*(C,\mathbf1)-2|E|/3 ,
$$
with $0\log0=0$. Paper B [7, Proposition 8.1] expresses the change in $\Phi$ under a prescription in terms of a relative entropy. We evaluate the first nonzero term of that relative entropy. Throughout this section $\sigma>0$ is fixed.

### 8.1. Uniform weights in a smaller box

**Proposition 8.1.** Fix $0\le\rho<r_0(\sigma)$ as in (9). Under (1), for $\|b-\mathbf1\|_\infty\le\rho$ the maximizer $\mu$ is unique and has potentials $\lambda$ satisfying
$$
 \log(n\mu_T)=(A^\top\lambda)_T,\qquad
 \|\lambda\|_\infty\le B_{\mathrm{pot}},\qquad c_1/n\le\mu_T\le C_1/n,
$$
where $B_{\mathrm{pot}},C_1,c_1>0$ depend only on $\sigma,\rho$.

*Proof.* We first produce feasible weights bounded above and below by positive constant multiples of $1/n$. Choose $\epsilon,\gamma>0$ so small that $\rho+\epsilon+\gamma<r_0(\sigma-3\gamma)$ and $\sigma>3\gamma$. The construction will also work at demands within $\epsilon$ of $b$.

Put weight $\gamma/n$ on every face and subtract its edge loads from the demand. The residual differs from one by at most $\rho+\epsilon+\gamma$. We average $n$ solutions for this same residual. Before each round exclude faces whose accumulated weight in previous rounds is at least $(1+\rho+\epsilon)/\gamma$. At any edge the accumulated load is at most $n(1+\rho+\epsilon)$, so at most $\gamma n$ faces are excluded there. This costs at most $3\gamma$ in slack. Equation (9) therefore gives the next solution. A face can exceed the cutoff by at most one round's load, at most $1+\rho+\epsilon$. Averaging and restoring the initial weights gives the desired bounds.

Let $\nu$ be such a solution at $b$. Compactness and strict concavity give a unique maximizer, positive because moving toward $\nu$ has infinite right derivative at a zero coordinate. Stationarity on $\ker A$ gives the potentials, since the constant vector on faces belongs to the row space of $A$. Write $\Lambda_T=\log(n\mu_T)$. We have
$$
 \sum_T\nu_T \Lambda_T=\sum_T\mu_T \Lambda_T\ge-|\mathcal F|/(en),\qquad
 \sum_T(\Lambda_T)_+\le n\sum_T\mu_T=O(n^3).
$$
The bounds on $\nu$ give $\sum_T|\Lambda_T|=O(n^3)$. Pairing $\Lambda$ with the difference of the two bounded solutions at $b\pm\epsilon\,\mathrm{sgn}(\lambda)$ gives $2\epsilon\sum_e|\lambda_e|=O(n^2)$.

To pass from this average to a single edge, put $s_u=n^{-1}\sum_v|\lambda_{uv}|$ over neighbors. At least $n/4$ extensions of $uv$ have $|\lambda_{uz}|\le8s_u$ and $|\lambda_{vz}|\le8s_v$, by (3) and Markov's inequality. Their contribution to the load gives
$$
 \lambda_{uv}\le\log(4(1+\rho))+8(s_u+s_v). \tag{33}
$$
On the faces through $u$ compare $\mu_{uvz}$ with $p_{uvz}=n^{-1}\exp(\lambda_{vz}-8s_v-8s_z)$. Then $p\le4(1+\rho)/n$ and $\sum_{T\ni u}|\log(np_T)|=O(n^2)$ by the global bound. On each such face
$$
 \log(\mu_{uvz}/p_{uvz})=(\lambda_{uv}+8s_v)+(\lambda_{uz}+8s_z).
$$
Each summand on the right depends on just one edge through $u$. Grouping by that edge gives
$$
 \sum_{T\ni u}(\nu_T-\mu_T)\log(\mu_T/p_T)
 =\sum_v(\lambda_{uv}+8s_v)\sum_{T\supset uv}(\nu_T-\mu_T)=0 .
$$
Only $\nu$ and $\mu$ must have equal loads. Since $\mu_T\log(\mu_T/p_T)\ge-p_T/e$, this gives $\sum_{T\ni u}\nu_T \Lambda_T\ge-O(n)$. As above $\sum_{T\ni u}(\Lambda_T)_+=O(n^2)$, so $\sum_{T\ni u}|\Lambda_T|=O(n^2)$.

In the link graph at $u$ put $\alpha_v=\lambda_{uv}$. The sum of $|\alpha_v+\alpha_z|$ over its edges is $O(n^2)$ by the last estimate and the global potential bound. Each vertex lies in $\Omega_\sigma(n^2)$ link triangles, since its degree is at least $(1+\sigma)n/2$ and adjacent vertices have at least $\sigma n$ common neighbors. On every such triangle
$$
 2|\alpha_v|\le |\alpha_v+\alpha_z|+|\alpha_z+\alpha_w|+|\alpha_w+\alpha_v|.
$$
Summing over the triangles with each choice of distinguished vertex counts each pair $O(n)$ times. Thus $s_u=O(1)$. Equation (33) gives a uniform upper bound $U$ on the potentials. The lower load bound gives $\lambda_{uv}\ge\log(1-\rho)-2U$, proving the proposition. $\square$

At unit demands, the exposure bound of Paper B [7, Section 3] now gives, throughout (1),
$$
 |\mathcal D(C)|\le\exp\big(\Phi(C)+O_\sigma(n^{3/2})\big),
$$
where $\mathcal D(C)$ denotes the integral decompositions. Indeed the error in that bound is at most $\pi|E|\sqrt{\max_T\mu_T}/3$. The multiplicative statement includes empty families. No integral lower bound in the enlarged region follows from this argument.

### 8.2. The inverse matrix at three distances

**Lemma 8.2.** Suppose $c_1/n\le w_T\le C_1/n$ and set $M=A\,\mathrm{diag}(w)A^\top$. For a constant depending only on $c_1,C_1,\sigma$,
$$
 |(M^{-1})_{ef}|\le B_{\mathrm{inv}}
 \begin{cases}
 1 & e=f,\\
 n^{-1} & |e\cap f|=1,\\
 n^{-2} & e\cap f=\varnothing .
 \end{cases} \tag{34}
$$

*Proof.* The off-diagonal terms of $AA^\top$ group uniquely by common vertex. At $u$ their matrix is the link adjacency matrix $L_u$. Its complement $\mathbf J-L_u$, including the diagonal, has row sum $D_u-q_{uv}$ at $v$. Using $2|ab|\le a^2+b^2$ on the complement and positive semidefiniteness of the all-ones matrix $\mathbf J$ gives
$$
 \xi^\top AA^\top \xi\ge\sum_{uv}(3q_{uv}-D_u-D_v)\xi_{uv}^2
 \ge\sigma n\|\xi\|_2^2 .
$$
Thus $M\succeq c_1\sigma I$. Write $M\xi=\upsilon$. On the star at $u$ take the principal block $H_u$ and restrict $\xi,\upsilon$ to $\xi_u,\upsilon_u$. The third edges of the faces give
$$
 H_u\xi_u=\upsilon_u-F_u\xi,\qquad
 (F_u\xi)_{uv}=\sum_{z\in L_{uv}}w_{uvz}\xi_{vz}.
$$
Each row of $F_u$ has at most $n$ entries and each column at most two. Hence $\|F_u\|_{2\to2}\le C_1\sqrt{2/n}$. The spectral bound gives first $\|\xi\|_2=O(n\|\upsilon\|_\infty)$, then $\|\xi_u\|_2=O(\sqrt n\|\upsilon\|_\infty)$. The equation in a single row gives
$$
 c_1\sigma |\xi_{uv}|\le |\upsilon_{uv}|+\frac{C_1}{n}(\|\xi_u\|_1+\|\xi_v\|_1). \tag{35}
$$
Since $\|\xi_u\|_1\le\sqrt n\|\xi_u\|_2$, the inverse has bounded maximum row sum in absolute value and, by symmetry, bounded column sum. The same applies to $H_u^{-1}$ by the spectral bound on that block and the single-row estimate within it.

For $\upsilon=\mathbf e_f$ we have $\|\xi\|_1=O(1)$. At a vertex $u\notin f$, the restricted vector $\upsilon_u$ vanishes. The column bound on $F_u$ now gives
$$
 \|\xi_u\|_1\le\|H_u^{-1}\|_{1\to1}(2C_1/n)\|\xi\|_1=O(1/n).
$$
Substitution into (35) gives all three bounds. $\square$

For two optima in Proposition 8.1, take $w_T$ to be the logarithmic mean of $\mu_T$ and $\mu'_T$, that is, their difference divided by the difference of their logarithms, with the common value at equality. It lies between the two weights. Subtracting the load equations gives the exact identity $b'-b=M(\lambda'-\lambda)$. Thus (34) also describes the effect of changing a single demand.

### 8.3. The quadratic correction

**Theorem 8.3.** Let $\mathcal P$ be an edge-disjoint family of faces, possibly sharing vertices. Delete its edges $F$ and keep every surviving face to form $J$. Write $d_v=\deg_F(v)$ and $d=\max_v d_v$. There exists $r_\sigma>0$ such that the following holds if $d\le r_\sigma n$. Let $\mu,\psi$ maximize unit-demand entropy on $C,J$, respectively. Let $u$ be the restriction of $\mu$ to surviving faces and $\ell$ its original mass on lost faces. With $A_J$ the residual incidence matrix, put
$$
 z=\mathbf1-A_Ju,\qquad M_0=A_J\,\mathrm{diag}(u)A_J^\top .
$$
Then
$$
 \begin{aligned}
 \Phi(J)-\Phi(C)-\sum_{T\in\mathcal P}\log\mu_T
 &=3|\mathcal P|-\ell-\tfrac12 z^\top M_0^{-1}z\\
 &\quad+O_\sigma\left(\frac d{n^2}\sum_v d_v^2\right).
 \end{aligned} \tag{36}
$$

For an explicit admissible fraction, let $c_1/n,C_1/n$ be common weight bounds from Proposition 8.1 for unit demands at slack at least $\sigma/2$. Put
$$
 \kappa=c_1\sigma/2,\quad K=2C_1/\kappa,\quad
 H_*=1+K+4K^2(1+K),\qquad
 r_\sigma=\min\left\{\frac{\sigma}{8},\frac{\kappa}{12H_*C_1}\right\}.
$$

*Proof.* The first term ensures $r_\sigma\le\sigma/8$. The degree loss increases $x$ by at most $d/n$, and the allowance on missing faces does not increase. Thus $J$ retains slack at least $\sigma/2$. Proposition 8.1 supplies common bounds $c_1/n,C_1/n$ for $u,\psi$. At $ab$ at most $d_a+d_b$ original faces were lost. Consequently
$$
 0\le z_{ab}\le C_1(d_a+d_b)/n,\quad
 \sum_{b:\,ab\in E(J)} z_{ab}=O_\sigma(d_a+|F|/n),\quad
 \|z\|_2^2\le\frac{2C_1^2}{n}\sum_v d_v^2.
$$
In particular $\|z\|_1=O_\sigma(|F|)$. Restrict the original potentials to the remaining edges. If $\theta$ is the residual potential minus this restriction, then $r_T=\log(\psi_T/u_T)=(A_J^\top\theta)_T$ and $M\theta=z$ for the logarithmic means of $u,\psi$. By the three cases of (34),
$$
 |\theta_{ab}|\le B_\sigma\left(\frac{d_a+d_b}{n}+\frac{|F|}{n^2}\right).
$$
Hence $\|r\|_\infty=O_\sigma(d/n)$ and $\|\theta\|_2=O_\sigma(\|z\|_2)$. To check the stated choice of $r_\sigma$, we keep the constants in Lemma 8.2. The spectral estimate gives $\|\theta\|_2\le n\|z\|_\infty/\kappa$. The estimate on the star at $v$ then gives
$$
 \|\theta_v\|_2\le\frac{\sqrt n}{\kappa}(1+\sqrt2 C_1/\kappa)\|z\|_\infty .
$$
Substituting in (35) with lower bound $\kappa$ gives $\|\theta\|_\infty\le (1+K+K^2)\|z\|_\infty/\kappa\le H_*\|z\|_\infty/\kappa$. We retain the larger constant $H_*$ from the formal proof of (34). Its term $4K^2(1+K)$ bounds the absolute column mass outside the two endpoint stars. Therefore $\|r\|_\infty\le 6H_*C_1d/(\kappa n)\le1/2$.

The logarithmic mean divided by $u_T$ is $\int_0^1 e^{sr_T}\,ds=1+O_\sigma(d/n)$. Each row sum of $M_0$ is at most three. Therefore $\|M-M_0\|_{2\to2}=O_\sigma(d/n)$. Since $M_0(\theta-M_0^{-1}z)=(M_0-M)\theta$, the spectral bound yields
$$
 \|\theta-M_0^{-1}z\|_2=O_\sigma((d/n)\|z\|_2).
$$
For the relative entropy of the two unnormalized weight vectors this gives
$$
 \begin{aligned}
 D(\psi\|u)&=\sum_T(\psi_T\log(\psi_T/u_T)-\psi_T+u_T)\\
 &=\sum_Tu_T(e^{r_T}r_T-e^{r_T}+1)\\
 &=\tfrac12\theta^\top M_0\theta+O_\sigma((d/n)\|\theta\|_2^2)\\
 &=\tfrac12 z^\top M_0^{-1}z+O_\sigma\left(\frac d{n^2}\sum_v d_v^2\right).
 \end{aligned}
$$
The third line uses the expansion $e^r r-e^r+1=r^2/2+O(|r|^3)$.

We extend $\psi$ by zero to the original faces. Adding weight one on each prescribed face restores the original loads. Since $\log\mu$ belongs to the row space of the original incidence matrix,
$$
 \sum_{T\in J}\psi_T\log u_T+\sum_{T\in\mathcal P}\log\mu_T
 =\sum_{T\in C}\mu_T\log\mu_T .
$$
Also $\sum_{T\in J}(\psi_T-u_T)=\ell-|\mathcal P|$. Substitution gives the identity of [7, Proposition 8.1] with $-D(\psi\|u)$ in place of the quadratic term and its error in (36). This proves the theorem. $\square$

For example, prescribe a single triangle in $K_n$ with every face allowed, $n\ge8$. The original weight is $1/(n-2)$. By symmetry the two residual weights are $a$ on faces meeting the prescribed vertices and $b$ on disjoint faces. A crossing edge and an outside edge give $(n-4)a=1$ and $3a+(n-5)b=1$. Hence
$$
 (n-2)a-1=\frac2{n-4},\qquad (n-2)b-1=-\frac6{(n-4)(n-5)}.
$$
The two relative changes have different orders even in the complete graph. Formula (36) concerns the fractional optimum. Paper B [7, Section 8] gives an obstruction to interpreting such a cost as the logarithm of an integral completion probability.

## 9. Remaining questions

The two cuts leave a finite-slack problem. For example, at $\sigma=1/(2m)$ the four-part construction gives $R^*(\sigma)\le\sigma/(2+\sigma)$. Theorem 1.2 determines its first-order term. It remains to determine whether this construction is extremal at these slacks. A separate question is whether the uniform potential bounds of Proposition 8.1 hold throughout the interior of the largest feasible box.

## Formalization

The [Lean companion](https://github.com/jtraverso/dense-triangle-decompositions/tree/paper-d-v1.0/preprints/DEMAND/05_formalization) uses Lean 4.35.0-rc3 with Mathlib at `c55e6e786f49`. The entry point is `PaperD.lean`. Theorem 1.1 combines `best_explicit_box` and `best_explicit_lower` with `optimal_linear` and `ratio_at_one`. The comparison `crossover` gives the switching point. Theorems 1.2 and 8.3 correspond to `universal_half` and `packing_response`. The demand bounds for the entropy maximizer appear in `demand_optimum`.

The build compiled all 263 project modules. We checked the axiom dependencies of 807 distinct declarations, including the 13 results queried together in `PaperD.lean`. The only axioms reported were `propext`, `Classical.choice`, and `Quot.sound`.

The proof of `robust_rows` uses finite estimates in place of the subsequence argument in Sections 5–7. To make the uniformity in Theorem 1.2 explicit, fix $0<c<1/2$. The declaration `effective_half` uses
$$
 \begin{aligned}
 \tau_0&=(1-2c)/7,\qquad \epsilon_0=10^{-18},\qquad d_0=\epsilon_0^{10}/1000,\\
 p_0&=\min\{d_0^2/1000,\tau_0/2\},\qquad e_0=p_0^2/20000,\\
 \theta_0&=\min\{\tau_0^2/64,e_0^3\tau_0/10^7\},\qquad
 \sigma_0(c)=\min\{e_0,\theta_0^{10}\tau_0/945\}.
 \end{aligned}
$$
The two terms in the last minimum impose $\sigma\le e_0$ and $945\sigma\le\theta_0^{10}\tau_0$. Under these conditions the finite argument gives radius $\sigma/(2+13\tau_0)$. Since $13c\tau_0<7\tau_0=1-2c$, this radius exceeds $c\sigma$. The repeated powers make this sufficient threshold very small. Theorem 1.1 gives a bound at every fixed slack without these restrictions.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

The author used ChatGPT and Codex (OpenAI) to explore arguments, check calculations, develop the Lean formalization, and edit the manuscript. Lean 4 and Mathlib were used to check the declarations in the formal companion. Certo Math 0.41.0 [9] checked polynomial signs. Two Python calculations used direct polynomial expansion and rational interpolation to check the Bernstein coefficients in Table 1. The author also used Claude (Anthropic) and Gemini (Google) to review the arguments and exposition. No AI system is listed as an author. The author is responsible for the statements, proofs, and exposition.

## References

[1] M. Delcourt, T. Lesgourgues, and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[2] Q. Liu. *A sharp local criterion for fractional triangle decompositions*. Version 1.1.0 (2026), Sections 2 and 4. <https://doi.org/10.5281/zenodo.25658002>. Version 1.3.0 (2026), Theorem 5. <https://doi.org/10.5281/zenodo.25820617>. [Manuscript and Lean sources](https://github.com/thriller1982/local-fractional-triangles/tree/4e93508780e9356197ac7c5c424119e911c99f4e).

[3] Q. Liu. *Fractional triangle decompositions of balanced tripartite graphs*. Version 1.2.0 (2026). <https://doi.org/10.5281/zenodo.25654564>. [Manuscript and Lean sources](https://github.com/thriller1982/fractional-tripartite-triangles/tree/99ee6fcb5126121c02a39c4e3cf370cc9ad32986).

[4] H. Lee. *Toward a high-dimensional Dirac's theorem*. *SIAM Journal on Discrete Mathematics* **39** (2025), 657–680. <https://doi.org/10.1137/24M1659509>

[5] B. Bollobás and V. Nikiforov. *Books in graphs*. *European Journal of Combinatorics* **26** (2005), 259–270. <https://doi.org/10.1016/j.ejc.2004.01.007>

[6] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Paper A, [Preprint 1.0](https://github.com/jtraverso/dense-triangle-decompositions/blob/v1.0/preprints/INTEGRAL/01_manuscript/integral_en.pdf) (2026). <https://doi.org/10.5281/zenodo.24611003>

[7] J. P. Traverso Gianini. *Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes*. Paper B, [Preprint 1.0](https://github.com/jtraverso/dense-triangle-decompositions/blob/v1.0/preprints/ENTROPY/01_manuscript/entropy_en.pdf) (2026). <https://doi.org/10.5281/zenodo.24611007>

[8] J. P. Traverso Gianini. *The exact Steiner triple system codegree threshold and stability of the Lee obstruction*. Paper C, Preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24788612> · [Formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000080&version=1).

[9] J. P. Traverso Gianini. *Certo Math*. Version 0.41.0 (2026). [Software and documentation](https://pypi.org/project/certo-math/0.41.0/).
