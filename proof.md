# Path factorization of flood polynomials

This file outlines the argument behind the classification of path factors. The manuscript ([paper/main.tex](paper/main.tex)) has the full proofs and the Question 6.1 result, and the Lean map below ties each step to its Lean declaration.

Notation: $P_j$ is the path on $j$ vertices, $C_j$ the cycle on $j\geq 3$ vertices, and $F_G$ the flood polynomial of $G$. A set of initially wet vertices floods $G$ if repeatedly wetting every vertex with at least two wet neighbors eventually wets all of $G$, and $F_G(x)=\sum x^{|S|}$ over the flooding sets $S$.

## Result

For positive integers $m,n$ and a graph $H$ on $d$ vertices, $F_{P_n}=F_{P_m}F_H$ holds exactly in these cases.

- $n=m$, with $H$ empty.
- $m=1$, $n=2$, with $H$ a single vertex.
- $m\geq 3$ and $n=2^r m$ for an integer $r\geq 1$, with $H\cong C_m\sqcup C_{2m}\sqcup\dots\sqcup C_{2^{r-1}m}$.

So $H$ is determined up to isomorphism, and a factorization exists exactly when $n=m$, $(m,n)=(1,2)$, or $m\geq 3$ and $n=2^r m$ with $r\geq 1$.

**Example.** For $m=3$ and $n=12=3\cdot 2^2$, the cofactor is $C_3\sqcup C_6$ on $9$ vertices. With $F_{P_3}=x^3+x^2$, $F_{C_3}=x^3+3x^2$ and $F_{C_6}=x^6+6x^5+9x^4+2x^3$,

$$F_{P_6}=F_{P_3}F_{C_3}=x^6+4x^5+3x^4,\qquad F_{P_{12}}=F_{P_6}F_{C_6}=x^{12}+10x^{11}+36x^{10}+56x^9+35x^8+6x^7.$$

The proof has two steps. Graph constraints show that $H$ is a union of cycles with $n-m$ vertices in total. An algebraic argument then shows that the cycle lengths are $m,2m,4m,\dots$.

## 1. Graph constraints

**Order.** $F_G$ is monic of degree $|V(G)|$, because the full vertex set is the only flooding set of that size. So $F_{P_n}=F_{P_m}F_H$ forces $d=n-m$.

**The two top coefficients.** Put $Q_G(z)=z^{|V(G)|}F_G(1/z)$. It counts the sets of initially dry vertices, by size, whose complement floods $G$. Let $\mathrm{el}(G)$ be the number of vertices of degree at least two, and $\mathrm{tr}(G)$ the number of edges whose two endpoints both have degree exactly two. Then $Q_G=1+\mathrm{el}(G)\,z+c_G\,z^2+\cdots$ with
$$2c_G=\mathrm{el}(G)\bigl(\mathrm{el}(G)-1\bigr)-2\,\mathrm{tr}(G)\qquad(|V(G)|\geq 2).$$
The reason is a count of dry pairs. A dry vertex of degree at most one can never get wet. For a dry pair of vertices of degree at least two, a nonadjacent pair floods in one round. An adjacent pair with at least one endpoint of degree at least three floods in at most two rounds. Two adjacent degree-two vertices stay dry, and these are the $\mathrm{tr}(G)$ bad pairs.

**Additivity.** $Q$ is multiplicative, so comparing coefficients in $Q_C=Q_AQ_B$ gives $\mathrm{el}(C)=\mathrm{el}(A)+\mathrm{el}(B)$ and $\mathrm{tr}(C)=\mathrm{tr}(A)+\mathrm{tr}(B)$ when all three graphs have at least two vertices.

**Paths.** $\mathrm{el}(P_j)=j-2$ for $j\geq 2$ and $\mathrm{tr}(P_j)=j-3$ for $j\geq 3$.

**The cofactor is 2-regular.** Suppose $m\geq 3$, $d\geq 2$ and $F_{P_n}=F_{P_m}F_H$. Additivity and the path values give $n-3=(m-3)+\mathrm{tr}(H)$, so $\mathrm{tr}(H)=n-m=d$. Consider the graph $T$ on $V(H)$ whose edges are the trigger edges. It has $d$ edges and maximum degree at most two, and its degrees sum to $2d$. So every vertex has $T$-degree exactly two, which means every vertex of $H$ has degree two in $H$.

**Cycles.** A finite graph with all degrees equal to two is a disjoint union of cycles, one per connected component. Sorting the lengths gives $H\cong C_{k_1}\sqcup\dots\sqcup C_{k_s}$ with $3\leq k_1\leq\dots\leq k_s$ and $\sum k_i=d$.

## 2. The small cases

**Cofactor with at most one vertex.** If $d=0$ then $n=m$. If $d=1$ then $F_H=x$ and $n=m+1$. For $m=1$ this is $(1,2)$, which works because $F_{P_2}=x^2=F_{P_1}\cdot x$. For $m\geq 2$ the path recurrence $F_{P_{m+1}}=xF_{P_m}+xF_{P_{m-1}}$ shows that $F_{P_{m+1}}=xF_{P_m}$ would force $xF_{P_{m-1}}=0$, which is impossible since $F_{P_{m-1}}$ is monic.

**Paths on one or two vertices.** Let $m\in\{1,2\}$, $n\geq 3$ and $d\geq 2$. Then $F_{P_m}=x^m$, so $F_H$ and $F_{P_n}$ have the same reversal, and hence
$$\mathrm{el}(H)=\mathrm{el}(P_n)=n-2,\qquad \mathrm{tr}(H)=\mathrm{tr}(P_n)=n-3=\mathrm{el}(H)-1.$$
Since $\mathrm{el}(H)=d-|\mathrm{Low}(H)|$ with $\mathrm{Low}$ the vertices of degree at most one, and $n=m+d$, we get $|\mathrm{Low}(H)|=2-m\leq 1$. This is impossible by the following obstruction.

*A graph with $|\mathrm{Low}(G)|\leq 1$ has $\mathrm{tr}(G)\neq\mathrm{el}(G)-1$.* Suppose equality. If some vertex $v$ has degree at least three, let $S$ be the vertices outside $\mathrm{Low}(G)\cup\{v\}$. Then $|S|=\mathrm{tr}(G)$ and only vertices of $S$ have positive $T$-degree, so $2\,\mathrm{tr}(G)\leq 2|S|$ is an equality and every $w\in S$ has $T$-degree two. The vertex $v$ has a neighbor $u\in S$, and $uv$ is then a trigger, which forces $\deg v=2$, a contradiction. If all degrees are at most two, then the degree-one vertices number at most one and, by parity of the degree sum, none. Every edge is then a trigger, and $\mathrm{tr}(G)=|E|=|V|-|\mathrm{Low}(G)|=\mathrm{el}(G)$, a contradiction.

So the cases $n=m$, $(m,n)=(1,2)$, and $m\geq 3$ with $d\geq 2$ are all that remain.

## 3. The rational substitution

Both recurrences $F_{P_{j+2}}=xF_{P_{j+1}}+xF_{P_j}$ and $F_{C_{j+2}}=xF_{C_{j+1}}+xF_{C_j}$ have characteristic equation $z^2=xz+x$. If $a+b=x$ and $ab=-x$ in a field, then
$$(a-b)\,F_{P_j}(x)=x\,(a^j-b^j)\quad(j\geq 1),\qquad F_{C_j}(x)=a^j+b^j\quad(j\geq 3).$$
The cycle formula starts from $a^3+b^3=x^3+3x^2$ and $a^4+b^4=x^4+4x^3+2x^2$.

Work in $\mathbb Q(t)$ with
$$a=-\frac{1+t}{t},\qquad b=ta=-(1+t),\qquad x=a+b=-\frac{(1+t)^2}{t}.$$
Then $ab=-x$ and $b=ta$, so
$$(a-b)\,F_{P_k}(x)=x\,a^k(1-t^k),\qquad F_{C_k}(x)=a^k(1+t^k).$$
Both $t$ and $x$ are transcendental over $\mathbb Q$, because $t$ is a root of $z^2+(x+2)z+1$ over $\mathbb Q(x)$. So substitution at $t$ or at $x$ is injective on $\mathbb Z[z]$.

Let $n=m+\sum_i k_i$ with all $k_i\geq 3$. Multiplying out and cancelling the common factor $x\,a^n\neq 0$, and then using injectivity, gives
$$F_{P_n}=F_{P_m}\prod_i F_{C_{k_i}}\iff(1-t^m)\prod_i\bigl(1+t^{k_i}\bigr)=1-t^n\ \text{ in }\mathbb Z[t].$$

## 4. Doubling and the least exponent

**Sufficiency.** The doubling factors telescope. By induction on $r$, for all $m$ at once,
$$(1-t^m)\prod_{i=0}^{r-1}\bigl(1+t^{2^i m}\bigr)=1-t^{2^r m},$$
because $(1-t^m)(1+t^m)=1-t^{2m}$.

**Necessity.** Let $\mathbf k=[k_1\leq\dots\leq k_s]$ be positive with $(1-t^m)\Phi(t)=1-t^n$, where $\Phi=\prod_i(1+t^{k_i})=\sum\varphi_jt^j$, and $s\geq 1$. The coefficients satisfy $\varphi_j\geq 0$, $\varphi_0=1$, $\varphi_j=0$ for $0<j<k_1$, and $\varphi_{k_1}\geq 1$. For $j>0$ the identity gives $\varphi_j-[m\leq j]\varphi_{j-m}=-[j=n]$.

1. $m\leq k_1$. If $k_1<m$, the identity at $j=k_1$ gives $\varphi_{k_1}\leq 0$.
2. $m\neq n$. If $m=n$, cancelling $1-t^m$ gives $\Phi=1$, contradicting $\varphi_{k_1}\geq 1$.
3. $k_1=m$. If $m<k_1$, the identity at $j=m$ reads $0-1=-[m=n]=0$.

So $k_1=m$, and cancelling $1+t^m$ against $1-t^m$ gives $(1-t^{2m})\prod_{i\geq 2}(1+t^{k_i})=1-t^n$. Induction on the length, for all $m$ at once, shows $\mathbf k=[m,2m,\dots,2^{r-1}m]$ and $n=2^r m$. The empty list gives $n=m$.

## 5. Assembly

Assume $F_{P_n}=F_{P_m}F_H$ with $n=m+d$.

- If $d\leq 1$, Section 2 gives case $n=m$, $d=0$ or case $(m,n)=(1,2)$, $d=1$.
- If $d\geq 2$ and $m\in\{1,2\}$, then $n\geq 3$ and Section 2 shows there is no $H$.
- If $d\geq 2$ and $m\geq 3$, Section 1 gives $H\cong C_{\mathbf k}$ for a sorted list of lengths $\geq 3$ with sum $d$, and Sections 3 and 4 give $\mathbf k=[m,\dots,2^{r-1}m]$ and $n=2^rm$. Since $d\geq 2$, $r\geq 1$.

Conversely each case holds by the examples above and the telescoping identity.

## Lean map

All names are in the namespace `FloodPolynomial`. The flood polynomial there is proved equal to the one in the adapted DeepMind source modules by `floods_iff_source` and `floodPolynomial_eq_source`. Graphs are `SimpleGraph (Fin d)`, so statements hold up to relabeling.

| Step | Declaration | File |
|---|---|---|
| Characterization (necessity, sufficiency, iff) | `pathFactor_structure`, `pathFactor_of_normal_form`, `pathFactor_graph_characterization` | `Classification.lean` |
| Existence classification | `pathFactor_classification` | `Classification.lean` |
| Monic, degree, order | `floodPolynomial_coeff_card`, `floodPolynomial_natDegree`, `order_of_path_factor` | `Graph.lean` |
| Two top coefficients | `reverse_coeff_one`, `twice_reverse_coeff_two` | `SourceBridge.lean` |
| Additivity | `counts_of_floodPolynomial_product` | `SourceBridge.lean` |
| Path values | `eligible_path`, `triggers_path` | `PathCoefficients.lean` |
| Trigger graph, 2-regularity | `two_regular_of_trigger_count`, `two_regular_of_path_factor` | `TriggerGraph.lean`, `PathFactorRegular.lean` |
| Cycle decomposition | `exists_sorted_cycleUnion`, `cycleUnion_perm` | `CycleUnion.lean` |
| Obstruction and small cases | `triggers_ne_eligible_sub_one`, `path_factor_of_order_le_one`, `not_hasPathFactor_small` | `TriggerObstruction.lean`, `SmallIndex.lean` |
| Binet-type evaluation | `eval_path_roots`, `eval_cycle_roots` | `PathCycleAlgebra.lean` |
| Substitution is injective | `x_transcendental`, `at_rat_injective` (private) | `PathCycleAlgebra.lean` |
| Path-cycle equation | `path_cycle_equation_iff` | `PathCycleAlgebra.lean` |
| Doubling | `cycleFactors_doubling` | `Doubling.lean` |
| Least exponent, classification | `first_factor` (private), `cycleFactors_classify` | `Doubling.lean` |

## Related work

Question 6.2 comes from the preprint of Saoub, Weselcouch, Wilhoit, and Wills (arXiv:2504.04233v1). Its Theorem 5.3 proves $F_{P_{2n}}=F_{P_n}F_{C_n}$ for $n\geq 3$, which is the case $r=1$ above. Its Section 6 gives $(m,n)=(3,9)$ as an example with no graph $H$, which agrees with the classification because $9/3=3$ is not a power of two.

Beaton, Brown, and Cameron, and Ng, study independence polynomials of paths and cycles. The proof above uses no result from either. The same substitution does turn the reversed flood polynomial of a cycle into the Binet form of its independence polynomial, but that link is not formalized.

- Karin R. Saoub, Michael Weselcouch, Trey Wilhoit, and Jackson Wills, *The flood polynomial of a graph*, [arXiv:2504.04233v1](https://arxiv.org/abs/2504.04233v1).
- Iain Beaton, Jason I. Brown, and Ben Cameron, *Independence equivalence classes of paths and cycles*, Australasian Journal of Combinatorics 75(1) (2019), 127–145, [arXiv:1810.05317](https://arxiv.org/abs/1810.05317).
- Boon Leong Ng, *Independence equivalence classes of paths*, Discrete Mathematics 346(1) (2023), 113143, [doi:10.1016/j.disc.2022.113143](https://doi.org/10.1016/j.disc.2022.113143), [arXiv:2105.01592](https://arxiv.org/abs/2105.01592).
