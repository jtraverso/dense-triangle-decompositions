# Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Paper B · Preprint 1.0 · November 28, 2026  
DOI 10.5281/zenodo.24611007

## Abstract

Let $G$ be a dense graph with a prescribed family of triangle faces, and let $S^*$ be the maximum of $-\sum_T x_T\log x_T$ over its permitted fractional decompositions. At fixed positive slack in the optimized fractional density region, a compatible host has $\log|\mathcal D|=S^*-2|E(G)|/3+O(n^{2-s})$ for every fixed $0<s<1/24$. The multiplicative upper bound has error $O(n^{3/2})$ in the exponent and also holds on an empty fiber. For the lower bound we reserve edges for absorption, run the packing on the remaining complex and recover its prefix from the completed design. For a uniformly chosen packing of $m\le n^2/100$ permitted faces, double counting gives the mean completion ratio with logarithmic error $O(m^2/n^2)$. An individual permitted face can nevertheless belong to every design.

MSC 2020: 05A16, 05B07, 05C70. Keywords: enumeration, fractional triangle decompositions, maximum entropy, random greedy packing.

## 1. The counting problem

On the complete graph with all faces permitted, every edge has $n-2$ possible third vertices. Giving every triangle weight $1/(n-2)$ assigns total weight one to each edge. On a general complex two adjacent edges can have quite different choices of third vertex. To count decompositions we need weights satisfying all those edge equations at once.

Let $G=(V,E)$ be a labeled graph on $n$ vertices and $H$ a family of its triangles. A member of $\mathcal D$ is an unordered set of faces partitioning $E$. Write $m=|E|$ and $b=m/3$. The matrix $A$ has a row for each edge, a column for each permitted triangle, and $A_{eT}=\mathbf1_{\{e\subset T\}}$. For $x\ge0$ with $Ax=\mathbf1$, summing the rows gives
$$
 m=\sum_{e\in E}\sum_{T\ni e}x_T=3\sum_{T\in H}x_T .
 \tag{1}
$$
Thus $b$ is both the mass of a fractional decomposition and the number of blocks of an exact one when one exists. Throughout, logs are natural and $0\log0=0$. Put
$$
 S(x)=-\sum_{T\in H}x_T\log x_T,\qquad
 S^*=\max\{S(x):x\ge0,\ Ax=\mathbf1\},\qquad L=A\mathbb Z^H .
 \tag{2}
$$
In the complete example symmetry and strict concavity give $S^*=b\log(n-2)$. The correction in the theorem amounts to subtracting two per block.

**Theorem 1.1.** Fix $\sigma>0$ and $0<s<1/24$. Suppose $d_1,d_2\ge0$, $\delta(G)\ge(1-d_1)n$, and each edge $uv$ has at most $d_2n$ common neighbors $w$ for which $uvw\notin H$. Assume
$$
 d_1/(137/637)+d_2/(137/500)\le1-\sigma. \tag{3}
$$
For all sufficiently large $n$, (2) has a strictly positive maximizer. For every such host,
$$
 |\mathcal D|\le\exp\{S^*-2b+O_\sigma(n^{3/2})\}. \tag{4}
$$
If $\mathbf1\in L$, then $\mathcal D\ne\varnothing$ and
$$
 \left|\log|\mathcal D|-(S^*-2b)\right|
       \le K_{\sigma,s}n^{2-s}. \tag{5}
$$
The threshold depends only on $\sigma,s$. In particular the constants are uniform over the permitted families, including families without any prescribed symmetry.

Kwan, Safavi and Wang [8, Theorem 1.7] count perfect matchings in Dirac hypergraphs using the maximum entropy of a fractional perfect matching. For uniformity three their correction is $2b$. In our matching hypergraph, the vertices are the $N=|E|$ graph edges and the hyperedges are the permitted faces. Its degree at $uv$ is the number of permitted faces through $uv$, which is $\Theta(n)$ and its maximum pair codegree is one. Disjoint graph edges have codegree zero. Thus its minimum degree is of order $\sqrt N$, while [8] requires degree of order $N^2$ or minimum pair codegree of order $N$. The lower bound here counts packings that can be completed in a dense simplicial complex at fixed slack.

Delcourt, Lesgourgues and Postle [1] treat fractional feasibility for complexes with simultaneous degree and missing-codegree bounds. Paper A [2] gives the integral criterion at the slack in (3). The shared Lean companion [4] lists the declarations for (4) and (5). The enumeration with prescribed color profiles in [3] assigns constraints to types of blocks. Here each face may be prescribed separately, so the maximizing weight must be controlled even at vertices with atypical links. Compatibility is used to complete a packing in the lower bound. On an empty fiber (4) holds directly.

## 2. Diffuseness of the maximizing weights

The first step supplies a feasible weight $\nu$ bounded above and below on every permitted face. For a constant $C$ depending only on the slack we require
$$
 (Cn)^{-1}\le\nu_T\le C/n
$$
To obtain it, we first cover a box of demands about $\mathbf1$ by nonnegative weights of order $1/n$.

For the constants in this argument take $\sigma_0=\min(1,\sigma)$, $\tau=\sigma_0/20$, $r=\beta\sigma_0/2$ and $B_0=21/20$. Removing at most $rn$ incident faces per edge leaves slack $\sigma_0/2$. Proposition 1.2 of Paper A then covers the entire demand box, since $\tau\le(\alpha\sigma_0/2)/(2+\alpha\sigma_0/2)$. In round $j+1$ omit faces whose accumulated weight is at least two. At most $jB_0/2$ faces at each edge can have reached that threshold. We may run $\lfloor2rn/B_0\rfloor+1$ rounds. The accumulated weight at a face is at most $2+B_0$, so averaging bounds each weight by $(2+B_0)B_0/(2rn)\le12/(\sigma_0 n)$. To get the positive seed, first put $\tau/n$ on each face. At any edge this uses at most $\tau$ of its demand. Apply the box estimate to the remaining demand, then restore the initial weights.

Every feasible weight lies in $[0,1]$. The compact feasible set therefore has a maximizer, unique by strict concavity. Moving a short distance from any boundary point toward $\nu$ gives infinite positive directional slope on its zero coordinates. The maximizer $\mu$ is consequently positive, and stationarity on $\ker A$ gives edge potentials $\lambda$ satisfying
$$
 \log(n\mu_T)=\sum_{e\subset T}\lambda_e . \tag{6}
$$
The additive normalization in the derivative can be distributed equally over the three edges. If $F$ is a decomposition, then
$$
 \sum_{T\in F}\log(n\mu_T)
   =\sum_{e\in E}\lambda_e
   =\sum_{T\in H}\mu_T\log(n\mu_T).
 \tag{7}
$$
The first equality counts each edge once in $F$, and the second uses its unit fractional load. Since both sides sum weights of total mass $b$ before the $\log n$ term is removed, $-\sum_{T\in F}\log\mu_T=S^*$.

We use relative entropy to obtain the uniform potential bounds needed in the packing. For positive $q$ put $D(p\|q)=\sum_T(p_T\log(p_T/q_T)-p_T+q_T)$. With $q_T=1/n$ the cross term $\sum_T(\nu_T-\mu_T)\log(\mu_T/q_T)$ vanishes by (6). Expanding the three relative entropies gives
$$
 D(\nu\|\mu)+D(\mu\|q)=D(\nu\|q)=O_\sigma(n^2).
$$
The lower seed bound controls the negative parts of $\log(n\mu_T)$ and $\sum n\mu_T=nb$ controls the positive parts, giving $\sum_T|\log(n\mu_T)|=O_\sigma(n^3)$. Take diffuse covers $w^\pm$ of $\mathbf1\pm\tau\,\mathrm{sgn}(\lambda)$. Interchanging the two sums in (6) yields
$$
 2\tau\sum_e|\lambda_e|
   =\sum_T(w_T^+-w_T^-)\log(n\mu_T)=O_\sigma(n^2).
$$

Write $s_u=n^{-1}\sum_{v:uv\in E}|\lambda_{uv}|$. At least $11n/20$ faces extend any edge $uv$. After excluding at most $n/8$ choices at each endpoint, the remaining extensions satisfy $|\lambda_{uw}|\le8s_u$ and $|\lambda_{vw}|\le8s_v$. The unit load at $uv$ now implies $\lambda_{uv}\le\log4+8(s_u+s_v)$. To control a single star, replace its incident potentials $\lambda_{uv}$ by $-8s_v$ while retaining the potentials on opposite edges. The resulting comparison weights on the star are at most $4/n$. Their negative logarithms after scaling by $n$ have sum $O_\sigma(n^2)$ by the global potential bound. The cross term again vanishes, this time by the unit loads on the star edges. It follows first that $D(\nu\|\mu)$ restricted to that star is $O_\sigma(n)$, and then that $\sum_{T\ni u}|\log(n\mu_T)|=O_\sigma(n^2)$.

To see the cancellation on the star, let $q'$ denote its comparison weights and put $\xi_v=-8s_v-\lambda_{uv}$. Only two incident potentials change on a face $uvw$. Consequently
$$
 \begin{aligned}
 \sum_{uvw\in H}(\nu_{uvw}-\mu_{uvw})\log(q'_{uvw}/\mu_{uvw})
 &=\sum_{v\in N(u)}\xi_v
       \sum_{w:\,uvw\in H}(\nu_{uvw}-\mu_{uvw})\\
 &=\sum_{v\in N(u)}\xi_v(1-1)=0.
 \end{aligned}
$$
On the left each unordered face containing the fixed $u$ is counted once; its log ratio is $\xi_v+\xi_w$. On the right its two contributions occur in their respective edge rows. The two unit loads are those of $\nu$ and $\mu$. The sum contains no load of $q'$.

In the link of $u$, put $l_v=\lambda_{uv}$. On every link triangle $vwz$ we have $2|l_v|\le|l_v+l_w|+|l_v+l_z|+|l_w+l_z|$. The link has minimum degree at least $11n/20$, so each $v$ occurs in $\Omega(n^2)$ ordered link triangles, while any link edge occurs $O(n)$ times. Summation bounds $\sum_v|l_v|$ by $O(1/n)\sum_{vw}|l_v+l_w|$. By (6) this last sum over link edges is $O_\sigma(n^2)$ using the star estimate and the global sum on opposite edges. Hence every $s_u$ is bounded. The upper bound on $\lambda_{uv}$ is now uniform, say $U$. Since the unit edge load is a sum of at most $n$ terms, (6) also gives $\lambda_{uv}\ge-2U$. In particular
$$
 e^{-6U}/n\le\mu_T\le W/n,\qquad W=e^{3U}. \tag{8}
$$

## 3. Exposing a uniform decomposition

Linial and Luria [5] used entropy to bound the number of Steiner triple systems from above. Kahn [9, Theorem 4.2] gives a general matching entropy inequality. The exposure calculation below gives an explicit coefficient for our incidence hypergraph. On the complete host the leading logarithm is $b(\log(n-2)-2)$, consistent with the asymptotic enumeration of Keevash [6, Theorem 2.2]. To carry the exposure argument to a prescribed complex, we compare each choice with its own face weight.

When the fiber is nonempty, we choose a decomposition uniformly at random, assign independent uniform priorities to the edges, and expose their blocks in decreasing priority order. Only the first edge encountered in a block pays the conditional entropy of its choice. At that edge compare the conditional law with the weights $\mu_T$ restricted to the still available candidates and renormalized. The nonnegativity of relative entropy bounds the cost by the negative log weight of the chosen block plus the log of the available candidate mass. Summing the first terms gives exactly $S^*$ by (7).

To evaluate the bound, we condition on a fixed decomposition and on a specified edge having priority $t$, before testing whether that edge is first in its block. Its other two block edges have priorities below $t$ with probability $t^2$. An alternative face through the edge has two other edges belonging to distinct blocks of the fixed decomposition. Each block has three edges whose priorities must all be below $t$, giving six independent tests below $t$. Those blocks are disjoint from the chosen block in edges. Conditional on the edge exposing its block, the expected candidate mass is thus at most $W/n+t^6$: the chosen block contributes at most $W/n$, and the other weights have total at most one. Jensen's inequality gives
$$
 \log|\mathcal D|\le S^*+m I(c),\qquad
 I(c)=\int_0^1 t^2\log(t^6+c^2)\,dt,\qquad c=\sqrt{W/n}.
 \tag{9}
$$
![Figure 1. The unshaded triangle is an alternative to the shaded block on the edge being exposed. Its other two edges lie in different shaded blocks, each of which supplies three priority tests.](figures/exposure.pdf)

In Figure 1, conditioning on $uv$ exposing its block fixes only the two comparisons in $uvx$. For the alternative $uvw$ the six comparisons take place in $uwp$ and $vwq$. Independence is required within the test for a single candidate. Linearity of expectation then sums the candidate weights.

Substitute $u=t^3$ so that $3t^2dt=du$. Integration gives
$$
 \begin{aligned}
 3I(c)&=\int_0^1\log(u^2+c^2)\,du\\
      &=\log(1+c^2)-2+2c\arctan(1/c).
 \end{aligned}
$$
The function $2c\arctan c-\log(1+c^2)$ vanishes at zero and has derivative $2\arctan c$. Thus $\log(1+c^2)\le2c\arctan c$. Using $\arctan c+\arctan(1/c)=\pi/2$ gives $3I(c)\le-2+\pi c$. Finally $2m\le n^2$, so
$$
 m I(c)\le-\tfrac23m+\tfrac{\pi\sqrt W}{6}n^{3/2}.
$$
This proves (4) after exponentiation. The correction $-2b$ here comes from the integral at $c=0$.

## 4. Reserving edges and following the greedy packing

For the lower bound assume $\mathbf1\in L$. Paper A supplies a decomposition and a permitted absorber for compatible residuals. Choose the reserve $X$ and its absorber $A_0$ in the original host at scale $n^{1-\zeta}$. Write $J$ for the complex after deleting their edges and $b_J=|E(J)|/3$. The installation bounds $\Delta(X\cup A_0)=O_\sigma(n^{1-\zeta})$. Each original edge $uv$ has at least $n^{1-2\zeta}/4$ permitted third vertices with both other edges in $X$. The exponent window used below is
$$
 s<\zeta,\qquad 2\zeta<a<\chi<\tfrac12-(5+\delta)a-\beta',
 \qquad \delta,\beta'>0. \tag{10}
$$
For any $s<1/24$ choose $2s<a<1/12$, then choose $\zeta$ between $s$ and $a/2$. Since $6a<1/2$, small positive $\delta,\beta'$ leave room for $\chi$. The uses of the strict inequalities are recorded in Table 1.

| Quantity | Scale | Use |
| --- | --- | --- |
| Remaining edge fraction | $n^{-a}$ | Stops the packing while loads can still be tracked. |
| Relative load error | $n^{-\chi}$ | With $\chi>a$, star errors fit inside the residual degree. |
| Candidates per residual edge | $\Omega(n^{1-2\zeta})$ | Dominates residual degree $O(n^{1-a})$. |
| Deleted maximum degree | $O(n^{1-\zeta})$ | Allows the entropy transfer with $s<\zeta$. |

Table 1. The common order $n$ is the original number of vertices. Deleting the reserve changes the number of edges and the fractional mass.

**Lemma 4.1 (entropy after deletion).** Suppose the original host has fixed slack $\sigma>0$. Delete edges of maximum degree $d=o(n)$ and retain all surviving faces, forming $J$. Then
$$
 (S_C^*-b\log n)-(S_J^*-b_J\log n)\le C_\sigma nd.
$$

**Proof.** The subhost loses at most $d$ neighbors per vertex. Among common neighbors that survive, it inherits exactly the original face permission. Its deficits may therefore be taken as $(d_1+d/n,d_2)$, which cost only $d/(\alpha n)$ in (3). For $n$ large this is below $\sigma_0/2$, so (8) applies again, with the constants for half slack, to the maximizer on $J$.

Each surviving edge loses at most $2d$ incident faces, and each original weight is at most $W/n$ by (8). Its missing load is at most $2Wd/n$. A zero discrepancy needs no correction. For a nonzero signed discrepancy $z$ on $J$, we take bounded covers of $\mathbf1\pm\tau' z/\|z\|_\infty$ at the surviving slack, subtract and rescale by $\|z\|_\infty/(2\tau')$. This corrects each weight by $O_\sigma(d/n^2)$ and preserves positivity for large $n$. On the resulting interval of weights the derivative of $-x\log(nx)$ is bounded, so the correction on $O(n^3)$ faces costs $O_\sigma(nd)$. The $O(n^2d)$ lost faces each carry normalized entropy $O_\sigma(1/n)$. The repaired cover is feasible on $J$. Its normalized entropy differs from that of the original maximizer by at most $O_\sigma(nd)$, which proves the lemma. $\square$

To return to the counting objective, use
$$
 (S_C^*-2b)-(S_J^*-2b_J)
 =[(S_C^*-b\log n)-(S_J^*-b_J\log n)]
        +(b-b_J)(\log n-2).
$$
The lemma bounds the first difference, and $0\le b-b_J\le nd/6$.

For the reserve of Paper A, Lemma 6.1, $d=\Delta(X\cup A_0)=O_\sigma(n^{1-\zeta})$. The displayed identity thus bounds the loss in the unnormalized objective $S^*-2b$ by $O_\sigma(n^{2-\zeta}\log n)$.

Keevash [6, Section 2] counts triangle-removal histories up to a stopping time and completes them. Kwan, Safavi and Wang [8, Section 4] use a fractional-weighted greedy process. Here the weights are those of the exact maximizer on $J$. At each step we select an available triangle $T$ with probability $\psi_T/Z_i$, where $Z_i$ is the sum of the weights of available triangles. After $i$ steps put $m_i=b_J-i$, $p_i=m_i/b_J$, and $k_i=p_i^2$. A free edge needs its two other block edges to survive, which accounts for the scale $k_i$. Let $d_e$ be its available incident weight and $y_e=d_e/k_i-1$. We freeze $y_e$ once $e$ is covered and stop all processes at the first failure of the load guard. The planned horizon is $t=\lfloor b_J(1-n^{-a})\rfloor$, so $p_t=n^{-a}+O(n^{-2})$. The guard stops at the first state with no available triangle or with $|y_e|>\gamma$ on a free edge, for a fixed small $\gamma>0$. For active steps
$$
 Z_i=m_i k_i(1+\bar y_i)
$$
because there are $3m_i$ free edges, each available triangle is counted three times, and $\bar y_i$ is the average relative deviation over the free edges.

Write $U_i$ for the maximum absolute relative deviation over edges, including frozen values. All expectations below are conditional on the current history. Write $h=1/m_i$, $k=k_i$, $R=(1-h)^{-2}$, and $u=d_e$. For a live edge let
$$
 \theta_e=\frac{\sum_{T=\{e,f,g\}}\psi_T(y_f+y_g)}u,\qquad
 w_e=\frac{\sum_{T\ni e}\psi_T^2}u,\qquad Q_e=u/Z_i ,
$$
where each sum is over available faces and $\{e,f,g\}$ denotes their three graph edges. The disappearance of $e$ freezes its process. Otherwise let $L_e$ be its lost incident weight, setting $L_e=0$ on disappearance. A surviving face through $e$ is lost by choosing a face through $f$ or $g$ other than itself. Linearity of the resource hypergraph counts each such face once, giving
$$
 \mathbb E L_e=\frac1{Z_i}\sum_{T=\{e,f,g\}}\psi_T(d_f+d_g-2\psi_T)
              =\frac{uk}{Z_i}(2+\theta_e-2w_e/k).
$$
On survival the next normalization is $k/R$. Thus
$$
 \mathbb E\Delta Y_e=(R-1)(1+y_e)(1-Q_e)-R\,\mathbb E L_e/k .
$$
Substitute $R-1=R(2h-h^2)$ and $Z_i=m_i k(1+\bar y_i)$. The two first-order constants cancel, leaving
$$
 \frac{\mathbb E\Delta Y_e}{R(1+y_e)}
 =\frac{h(2\bar y_i-\theta_e)}{1+\bar y_i}
   +\frac{2h w_e}{k(1+\bar y_i)}-h^2-(2h-h^2)Q_e .
$$
If the active guard is $\gamma$, then $|2\bar y_i-\theta_e|\le4U_i$, $w_e\le W/n$ and $Q_e=O(1/m_i)$. Choose $\gamma$ small and the minimum remaining mass large enough that $4R(1+\gamma)/(1-\gamma)\le4+\delta$. This proves the drift bound $(4+\delta)U_i/m_i+O(1/(nm_i k_i)+1/m_i^2)$.

A chosen face destroys at most three candidate faces at a surviving $e$, so $0\le L_e\le3W/n$ and $\mathbb E L_e^2\le(3W/n)\mathbb E L_e$. Using the preceding identity bounds the one-step second moment by $O(m_i^{-2}+(nm_i k_i)^{-1})$. Now $k_i=(m_i/b_J)^2$, so summing $b_J^2/m_i^3$ to the horizon gives $O(n^{2a})$. Summing $m_i^{-2}$ gives $O(n^{-2+a})$. The resulting variance bound is $V=O(n^{-1+2a})$; the jump bound is $J_0=O(n^{-1+2a})$ from $1/(nk_i)+1/m_i$. With $v_n=n^{-1/2+a+\beta'}$, Freedman's exponent $v_n^2/(2(V+J_0v_n))$ is at least a constant times $n^{2\beta'}$. This is an unconditional estimate for the predictably stopped process. A union over at most $n^2$ edges still has failure probability tending to zero.

The sum of the drift remainders is $O(n^{-1+2a}+n^{-2+a})=o(v_n)$. On the simultaneous martingale event we therefore have
$$
 U_j\le 2v_n+(4+\delta)\sum_{i<j}U_i/m_i,\qquad
 \sum_{i<t}1/m_i=a\log n+O(1).
$$
Iterating the first inequality multiplies $v_n$ by at most a constant times $n^{(4+\delta)a}$. Condition (10) puts the resulting bound below $n^{-\chi}$. This applies on a first crossing step, so the process reaches the stated horizon on the simultaneous event. For the star estimate, let $l_i$ be the residual degree at a fixed graph vertex and stop its martingale as soon as the current load error exceeds $n^{-\chi}$. Each chosen face through that vertex removes two star edges. The sum of the available loads on the star counts such a face twice. Consequently the conditional mean decrease at an active step is
$$
 \frac{\sum_{e\ \mathrm{free\ in\ the\ star}}d_e}{Z_i}
  =\frac{l_i}{m_i}+O(n^{1-\chi}/m_i).
$$
A decrease is either zero or two. Its conditional second moment is twice its mean, so the predictable variance is $O(n\sum_{i<t}1/m_i)=O(n\log n)$ and the jumps are bounded. Freedman's inequality, with a threshold $n^{1/2+\eta}$ for any fixed $0<\eta<1/2-a$, bounds the maximum martingale fluctuation simultaneously over all $n$ stars with probability tending to one. These are estimates for the stopped star processes.

On the load event, the finer star stop is never reached before the horizon. The recursion for $l_i$ has multiplier $1-1/m_i=m_{i+1}/m_i$. Iterating to step $j$ weights the martingale increment from step $i$ by $m_j/m_{i+1}$. These weights are increasing in $i$ and lie in $[0,1]$, so summation by parts bounds the accumulated martingale term by twice its maximum partial sum. The total drift error is $O(n^{1-\chi}\log n)$ and the initial term is $l_0m_t/b_J=O(n^{1-a})$. Since $a<\chi$ and $1/2+\eta<1-a$, the residual degree is $O(n^{1-a})$. The simultaneous load and star events give good ordered histories of total probability at least $1/2$ for large $n$. On these histories
$$
 Z_i=b_Jp_i^3(1+O(n^{-\chi})). \tag{11}
$$

## 5. Reading the prefix from its completion

**Lemma 5.1 (covering the residual edges).** Let the reserve be edge-disjoint from the residual graph. Suppose every residual edge $e=uv$ has at least $K$ candidates $w$ with $uvw$ permitted and $uw,vw$ in the reserve. If the residual maximum degree is $D$ and $K\ge32D$, the residual edges have covering triangles using distinct reserve edges.

**Proof.** We choose an auxiliary vertex $W_e$ independently and uniformly from the candidates for each residual edge $e$. Let $p_{ef}$ be the probability that the two choices use a common reserve edge. Condition on $W_e=w$ for $e=uv$. At most $2D$ edges $f$ share an endpoint with $e$; each can conflict only by choosing $w$, at cost at most $1/K$. A disjoint edge $f$ can conflict only if it contains $w$ and chooses $u$ or $v$, giving at most $D$ possibilities at cost $2/K$. Therefore $\sum_f p_{ef}\le4D/K$. Assign each conflict event the local-lemma variable $2p_{ef}$. Its neighbors share a choice at $e$ or $f$, so their assigned variables sum to at most $16D/K\le1/2$ once $K\ge32D$. The product of their complements is then at least $1/2$. The asymmetric local lemma gives a choice avoiding all conflicts. $\square$

For each good prefix, (10) gives $K\ge32D$ for large $n$. Removing the prefix, the covering triangles and a basal decomposition of the absorber from the original edge indicator shows that the unused reserve is lattice-compatible. The absorber completes it. A covering face uses two edges of $X$; every face of the final absorber partition has all its edges in $A_0\cup X$. Neither kind can be a face of $J$. The faces of the finished design wholly in $J$ therefore recover exactly the unordered prefix. Each finished design accounts for at most $t!$ ordered histories, even when a prefix has several completions.

**Conclusion of the proof of Theorem 1.1.** For an ordered prefix $\pi=(T_1,\ldots,T_t)$ write $P$ for its unordered faces. Its probability has the exact factorization
$$
 -\log\Pr(\pi)=-\sum_{T\in P}\log\psi_T+\sum_{i<t}\log Z_i .
 \tag{12}
$$
Use (6) on $J$ to compare the first sum with $S_J^*$. The covered edges occur once in the sum of their potentials. There are $3(b_J-t)$ uncovered edges, each of bounded potential, and the normalization costs $(b_J-t)\log n$. Since $b_J-t=O(n^{2-a})$, the first term in (12) is $S_J^*+O_\sigma(n^{2-a}\log n)$. Equation (11) evaluates the second term as
$$
 t\log b_J+3\sum_{i<t}\log p_i+O(t n^{-\chi}).
$$
The good histories carry probability at least $1/2$, so the reciprocal of their maximum probability gives a lower count up to a factor of two. Divide by $t!$ to forget the order. The remaining two contributions are
$$
 \begin{aligned}
  \sum_{i<t}\log p_i &=-b_J+O(n^{2-a}\log n),\\
  t\log b_J-\log(t!) &= b_J+O(n^{2-a}\log n).
 \end{aligned}
$$
For the first, compare the sum to $b_J\int_0^1\log p\,dp=-b_J$ and bound the omitted interval of length $O(n^{-a})$. The second is Stirling's estimate with $b_J-t=O(n^{2-a})$. The coefficient three in (11) and the one factorial now give $-3b_J+b_J=-2b_J$. Hence
$$
 \log|\mathcal D|\ge S_J^*-2b_J-O_{\sigma,s}(n^{2-a}\log n)
                 \ge S^*-2b-O_{\sigma,s}(n^{2-\zeta}\log n).
$$
As $s<\zeta$, the last error is $O_{\sigma,s}(n^{2-s})$. Combining this estimate with (4) proves (5). $\square$

## 6. Prescribing triangles

Let $P$ be a packing of permitted triangles and let $E_P$ be its union of edges. Delete those edges and retain all faces supported by the remaining graph to obtain $J$. Removing $P$ from a completion gives an exact design of $J$; adjoining $P$ gives the inverse. If $d=\Delta(E_P)$, the residual parameters are $d_1+d/n,d_2$. Indeed a vertex loses at most $d$ neighbors, and a missing face at a surviving common neighbor was already missing. Thus $d\le\alpha\sigma n/2$ leaves slack at least $\sigma/2$.

Suppose also that $\mathbf1_{E(J)}\in L(J)$. For a host obtained by enlarging an index-two base, Paper A, Section 8.1 tests this condition using the original character and the odd faces that survive. Applying (5) to $J$ and using $|E(J)|=|E|-3|P|$ gives
$$
 \log|\{D\in\mathcal D:P\subseteq D\}|
 = S^*(J)-2(b-|P|)+O_{\sigma,s}(n^{2-s}).
$$
In the original fractional program, setting $x_T=1$ on $P$ forces all other faces meeting $E_P$ in an edge to have weight zero. The remaining unit-load equations are exactly those on $J$. The forced variables contribute zero entropy, so $S^*(J)$ is also the conditional fractional optimum. The error still has the scale of the global count.

Even a linear number of prescriptions can prevent completion on a complete host. For $n\equiv1,3\pmod6$, $n\ge7$, fix $v,x,y$ and pair off the other vertices. Prescribe $vab$ for each pair $ab$, and also $xyw$ for one paired vertex $w$. These $(n-1)/2$ blocks are edge-disjoint. Only $vx,vy$ remain at $v$, so their covering block would have to be $vxy$. Its edge $xy$ is already used.

## 7. Local estimates for completion ratios

The error in Section 6 can exceed the change in log count caused by prescribing a linear number of triangles. A finer estimate is available when we specify how the prescription is sampled. Write $H_0=|H|$, $b=|E|/3$ and let $\mathcal P_m$ be the unordered packings of $m$ permitted triangles. Two triangles of a packing may share a vertex. Choose $P$ uniformly from $\mathcal P_m$ and, independently, $D$ uniformly from the full designs.

**Proposition 7.1.** At fixed positive slack on a compatible host, for every integer $0\le m\le n^2/100$ and all sufficiently large $n$,
$$
 \log\mathbb E_P\,\Pr_D(P\subseteq D)
 =m\log(b/H_0)+O(m^2/n^2).
$$

**Proof.** Count pairs $(P,D)$ with $P\subseteq D$. For fixed $D$, any $m$ of its $b$ blocks form such a $P$. Dividing by the number of choices of $P$ and of $D$ gives
$$
 \mathbb E_P\,\Pr_D(P\subseteq D)=\frac{\binom bm}{|\mathcal P_m|}.
$$
After $i$ ordered choices there are $3i$ used edges. At most $n-2$ faces contain each edge. The number of possibilities for the next block lies between $H_0-3i(n-2)$ and $H_0$, whence
$$
 \prod_{i=0}^{m-1}(H_0-3i(n-2))\le m!|\mathcal P_m|\le H_0^m.
$$
The minimum degree gives $b\ge n^2/8$, and each edge belongs to at least $11n/20$ faces. Summing over edges gives $H_0\ge(11n/20)b$. Thus $m\le n^2/100$ implies $i/b\le 8/100$ and $3i(n-2)/H_0\le24/55<1/2$. The inequality $-2x\le\log(1-x)\le0$ bounds the log error in replacing $m!\binom bm$ by $b^m$ and $m!|\mathcal P_m|$ by $H_0^m$. In each case the sum of the errors is $O(m^2/n^2)$. This proves the estimate. $\square$

Every fractional decomposition has face weights of total mass $b$ by (1). Thus $b/H_0$ is the arithmetic mean of these weights over the permitted faces. The logarithmic error is bounded for $m=O(n)$ and tends to zero for $m=o(n)$.

For a fixed prescription there need be no relation of this precision to individual fractional weights. In the example after Paper A, Corollary 8.2, every design uses a particular face $T$. Its marginal is one, whereas (8) bounds its entropy-maximizing weight by $W/n$. The discrepancy persists after prescribing linearly many vertex-disjoint faces away from $T$. Choose them inside one design. After $i$ choices, the vertices already used and those of $T$ exclude at most $(3i+3)(n-1)/2$ blocks, while the design has at least $(1-d_1)n^2/6$ blocks. Thus we can choose $\lfloor cn\rfloor$ for any fixed $0<c<(1-d_1)/9$. The resulting $P$ and $P\cup\{T\}$ each have compatible residuals and maximum deleted degree two. They have exactly the same completions. This rules out a uniform one-step bound of order $1/n$ under those hypotheses. A pointwise log estimate for an entire fixed linear packing in a general mixed host remains open.

On the complete host, symmetry transfers a matching count to a fixed prescription. Suppose $P$ consists of $r$ vertex-disjoint triples. The number of such prescriptions is $M=n!/((n-3r)!6^r r!)$. If $N_r(D)$ counts the $r$-block vertex-disjoint matchings of $D$, relabeling gives $\Pr(P\subseteq D)=\mathbb E_D N_r(D)/M$. Tang and Zhao [7, Theorem 1.3] bound $N_r(D)$ about $M/(n-2)^r$. The small-matching estimate in their theorem applies for $r\le m_0/3$, where $m_0=\lfloor n/3\rfloor$ bounds the number of disjoint triples on $n$ vertices. It gives
$$
 \log\Pr(P\subseteq D)=-r\log(n-2)+O(r^3/n^2),
 \qquad 0\le r\le\lfloor n/3\rfloor/3
$$
for $n\equiv1,3\pmod6$, $n\ge3$. This use of symmetry requires a complete host and vertex-disjoint prescriptions. Lee [10] studies matching statistics at a common activity in regular incidence hypergraphs, including partial designs. Section 8 treats the change in the fractional objective for a prescribed packing on a mixed host.

## 8. The fractional cost of a fixed prescription

Section 6 identifies the exact residual counting problem. We can compare its fractional objective directly with that of the original host. Write $\Phi(X)=S^*(X)-2|E(X)|/3$ for a host $X$. Let $P$ be a prescribed packing, let $d_v$ be the degree of $v$ in its used edges, and let $\mu$ be the maximizing weight on the original host $C$.

**Proposition 8.1.** If $C$ and the residual $J$ both have fixed positive slack in (3), then
$$
 \left|\Phi(J)-\Phi(C)-\sum_{T\in P}\log\mu_T\right|
   \le \frac{C_\sigma}{n}\sum_v d_v^2.
$$

**Proof.** Put $m_P=|P|$. Let $u$ be the restriction of $\mu$ to surviving faces, $\psi$ the maximizer on $J$, and $\ell$ the total $\mu$-weight of lost faces. The two masses are $\sum_T u_T=b-\ell$ and $\sum_T\psi_T=b-m_P$. Extending $\psi$ by weight one on $P$ and zero on the other lost faces gives an exact cover of the original edge demands. Summing the original edge potentials against this cover gives the same value as summing them against $\mu$. Thus $-\sum_{T\in J}\psi_T\log u_T=S^*(C)+\sum_{T\in P}\log\mu_T$. Expanding the relative entropy from Section 2 gives
$$
 \Phi(J)-\Phi(C)-\sum_{T\in P}\log\mu_T=3m_P-\ell-D(\psi\|u).
$$
Every deleted edge carries weight one. If a lost face is counted $k$ times in this sum, its excess multiplicity is $k-1\le\binom{k}{2}$. Two deleted edges in a face meet at one vertex and determine that face. Equation (8) therefore gives
$$
 0\le 3m_P-\ell\le \frac{W}{n}\sum_v\binom{d_v}{2}.
$$

Let $z=\mathbf1-A_Ju$ be the missing load on the residual edges. Any lost face through a surviving edge $vw$ uses a deleted edge incident with $v$ or $w$. Hence $z_{vw}\le W(d_v+d_w)/n$ and $\|z\|_2^2\le (2W^2/n)\sum_v d_v^2$.

We also need a lower bound on $A_JA_J^\top$. For a real vector $x$ on residual edges, the diagonal part of $\|A_J^\top x\|_2^2$ is at least $(1-2d_1'-d_2)n\|x\|_2^2$, with $d_1'$ the degree deficit used for $J$. At the star of $v$, the complete sum of cross terms is $(\sum_i x_{vi})^2-\sum_i x_{vi}^2$. For each incident edge $vi$, at most $(d_1'+d_2)n$ other edges $vj$ in this star lack the face $vij$. The bound $2|x_{vi}x_{vj}|\le x_{vi}^2+x_{vj}^2$ controls the omitted terms. Summing over stars counts each squared edge coordinate twice. It follows that
$$
 \|A_J^\top x\|_2^2\ge[(1-4d_1'-3d_2)n-2]\|x\|_2^2
                      \ge \kappa n\|x\|_2^2
$$
for a positive absolute $\kappa$ and sufficiently large $n$, by Table 3 of Paper A.

Finally $\log(\psi_T/u_T)=(A_J^\top\theta)_T$ for the difference $\theta$ of the new and old edge potentials on $J$. Both weights are at least $c_\sigma/n$. The derivative of the exponential between their logarithms is therefore at least $c_\sigma/n$. We obtain
$$
 \begin{aligned}
 D(\psi\|u)+D(u\|\psi)
 &=\sum_{T\in J}(\psi_T-u_T)(A_J^\top\theta)_T=\langle z,\theta\rangle\\
 &\ge (c_\sigma/n)\|A_J^\top\theta\|_2^2
 \ge c_\sigma\kappa\|\theta\|_2^2 .
 \end{aligned}
$$
Cauchy's inequality now gives $D(\psi\|u)\le\|z\|_2^2/(c_\sigma\kappa)$. Both terms on the right of the entropy identity are nonnegative before subtraction. The preceding bounds give the assertion. $\square$

For $O(n)$ vertex-disjoint prescribed triangles, $\sum_v d_v^2=12m_P$, so the fractional error is bounded. To see what is still needed for a pointwise counting estimate, write $R(X)=\log|\mathcal D(X)|-\Phi(X)$ when $X$ is compatible. The deletion bijection then gives
$$
 \log\Pr(P\subseteq D)
 =\sum_{T\in P}\log\mu_T+R(J)-R(C)
       +O_\sigma\!\left(n^{-1}\sum_v d_v^2\right).
$$
This identity is for compatible $C$ and $J$. The difference of remainders needs control at the scale of the prescription. The separate errors in (5) are too large at that scale.

**Lemma 8.2 (edges of small support).** Fix $\sigma>0$. For all sufficiently large $n$, in every compatible host satisfying (3), let $S$ consist of the edges that lie in at most $\lfloor\beta\sigma n/2\rfloor$ faces occurring in some design, where $\beta=137/500$. Then $|S|\le3$. If $S$ is nonempty, a face occurring in a design contains every edge of $S$.

**Proof.** Call a face supported if it occurs in a design. Select between one and four distinct edges of $S$ and forbid the union of their supported faces. At a selected edge, every forbidden face through it belongs to its support. At any other edge each selected edge contributes at most one forbidden face, because two edges determine at most one triangle. For large $n$ the deletion budget of Paper A, Corollary 8.2 applies. There is a design using at most one forbidden face, and that face must contain every selected edge. Four selected edges are impossible. When there are at most three, they lie together in a supported face. $\square$

**Proposition 8.3 (logarithmic obstruction).** There are fixed $\sigma,c>0$ and arbitrarily large compatible hosts $C$ of slack at least $\sigma$ with two packings $P_1,P_2$ of vertex-disjoint blocks, each of size $\lfloor cn\rfloor+1$, each having a compatible residual $J_i$. For the uniform design $D$,
$$
 \max_{i=1,2}\left|\log\Pr(P_i\subseteq D)-\big(\Phi(J_i)-\Phi(C)\big)\right|
 \ge \tfrac12\log n-O(1).
$$
The same bound holds with $\sum_{T\in P_i}\log\mu_T$ as the prediction.

**Proof.** Take the family from Paper A, Section 7, with its number of parts fixed and one odd face $T$ restored as in Corollary 8.2. Prescribe a common prefix $Q$ of $\lfloor cn\rfloor$ vertex-disjoint blocks away from $T$, chosen inside a design, with $c$ small compared with the slack. The residual is still compatible and forces $T$. Its three edges have singleton support, so every other edge has linearly many supported faces. Choose an edge away from $Q$ and $T$. If $c$ is small enough, linearly many of its supported faces also avoid their vertices. Their conditional probabilities sum to at most one. Thus some such face $S$ has positive conditional probability $O_\sigma(1/n)$. The prescriptions $Q\cup\{T\}$ and $Q\cup\{S\}$ have the same size and maximum deleted degree two. Their probabilities differ by a factor of order at least $n$, while the ratio of their products of fractional weights is bounded by (8). Subtracting the two log predictions cancels the common prefix. The observed difference is at least $\log n-O(1)$ and the predicted difference is bounded. The triangle inequality gives the stated factor $1/2$ for the weight prediction. In each packing $\sum_v d_v^2=12|P_i|=O(n)$, so Proposition 8.1 changes each prediction by at most a constant. $\square$

In particular, a uniform additive error bounded independently of $n$ cannot hold for fixed linear packings, even at maximum deleted degree two.

There is an exact law in a family with enough symmetry. Suppose every permutation of the $d$ neighbors of a vertex $r$ is induced by an automorphism of a compatible host fixing $r$. Each design pairs the neighbors of $r$ in a perfect matching. The induced matching is uniform, since the automorphisms act transitively on these matchings. Prescribing $m_P$ disjoint tip pairs at $r$ leaves $d-2m_P$ free neighbors. The ratio of the two matching counts is therefore
$$
 \Pr(P\subseteq D)
   = \frac{(d-2m_P-1)!!}{(d-1)!!}
   = \prod_{i=0}^{m_P-1}\frac1{d-2i-1},
 \qquad 0\le 2m_P\le d.
$$
The convention is $(-1)!!=1$. The argument needs transitivity on perfect matchings of this one neighborhood. Prescriptions at several roots would require information about their joint matching law. For an incomplete example, delete the three edges of one block from an admissible complete host. A design containing that block exists by relabeling. The remaining host is compatible, and all surviving neighbors of a vertex of the deleted block are interchangeable.

The product also gives a small absolute error in the logarithm when a positive fraction of the neighbors remains. If $2m_P/d\le1-\delta$ with fixed $\delta>0$, its logarithm is $-m_P\log d$ minus the sum of $\log(1-x)$ at the midpoints $x=(2i+1)/d$. The intervals have length $2/d$. On them the second derivative has absolute value at most $\delta^{-2}$, so the midpoint error in the sum is at most $m_P/(6\delta^2d^2)$. Integrating $\log(1-x)$ from $0$ to $2m_P/d$ gives
$$
 \log\Pr(P\subseteq D)
 =-m_P\log d+m_P+\frac{d-2m_P}{2}\log(1-2m_P/d)
   +O_\delta(m_P/d^2).
$$

Table 2 summarizes how the choice of prescription enters the completion probability. In the last row, all prescribed blocks have the same root.

| Prescription | Hypothesis | Quantity determined |
| --- | --- | --- |
| Uniform packing of $m$ faces | Compatible host, $m\le n^2/100$ | Log of the mean completion probability up to $O(m^2/n^2)$ (Proposition 7.1). |
| Fixed packing | Original and residual hosts have fixed slack | Fractional change up to $O_\sigma(n^{-1}\sum_v d_v^2)$. The log probability can differ by at least $\tfrac12\log n-O(1)$ even for disjoint blocks (Propositions 8.1 and 8.3). |
| Fixed pairs in one star | Compatible host with interchangeable neighbors at the root | Exact probability from the ratio of perfect matching counts. |

Table 2. Completion estimates for random and fixed prescriptions.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with the Lean development, the review of constants and the preparation of this manuscript. Lean and mathlib were used to check the formal statements identified in the shared companion. The author remains responsible for the arguments, citations, code and presentation.

## References

[1] M. Delcourt, T. Lesgourgues and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[2] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Paper A, preprint 1.0 (2026). DOI 10.5281/zenodo.24611003.

[3] J. P. Traverso Gianini. *Counting Steiner triple systems and Latin squares with prescribed color statistics*. Author's preprint 1.0 (2026). Reserved DOI 10.5281/zenodo.24308221.

[4] J. P. Traverso Gianini. *Triangle decompositions in dense simplicial complexes: a shared Lean companion*. Supplement to Papers A and B, preprint 1.0 (2026). See the entries on potential bounds, deletion, stopped loads, cover and score recovery.

[5] N. Linial and Z. Luria. *An upper bound on the number of Steiner triple systems*. Random Structures & Algorithms 43 (2013), 399–406. <https://doi.org/10.1002/rsa.20487>

[6] P. Keevash. *Counting designs*. Journal of the European Mathematical Society 20 (2018), 903–927. <https://doi.org/10.4171/JEMS/779>

[7] Y. Tang and Y. Zhao. *Counting near-spanning matchings in Latin squares and Steiner triple systems*. arXiv:2609.11006v2 (2026). <https://arxiv.org/abs/2609.11006v2>

[8] M. Kwan, R. Safavi and Y. Wang. *Counting perfect matchings in Dirac hypergraphs*. Combinatorica 46 (2026), article 5. <https://doi.org/10.1007/s00493-025-00194-8>

[9] J. Kahn. *Asymptotics for Shamir's problem*. Advances in Mathematics 422 (2023), 109019. <https://arxiv.org/abs/1909.06834>

[10] H. Lee. *Matching statistics in regular hypergraphs and applications*. arXiv:2611.17197v1 (2026). <https://arxiv.org/abs/2611.17197v1>
