# Halperin's Toral Rank Conjecture in Rank Five for Poincaré Duality and General Spaces

**[Qian Peng](https://orcid.org/0009-0009-2486-2485)** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **[Peiwei Wu](https://orcid.org/0009-0008-3096-1669)**

Preprint | 2026-12-13 | Version 3.1.0 | [Manuscript](main.pdf) | [Source](main.tex) | [Zenodo collection DOI 10.5281/zenodo.25133709](https://doi.org/10.5281/zenodo.25133709) | [Repository](https://github.com/zxcipo753/halperin-toral-rank-conjecture-rank-five-poincare-duality) | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Main results

**Theorem 1.1.** Let $A$ be a nonnegatively graded unital commutative differential graded algebra over a field $k$ of characteristic zero, with $H^0(A)=k$ and finite-dimensional cohomology. For closed $a_i\in A^{w_i}$ of even degrees $w_i\ge 2$, set

$$
C=A\otimes_k\Lambda(e_1,\ldots,e_5),\qquad |e_i|=w_i-1,\qquad de_i=a_i.
$$

If $H(C)$ has Poincaré duality, equivalently if $H(A)$ does, then $h=\dim_k H(C)\ge 32$. The formal dimension $D$ of the fiber may be even or odd. No degree-two class is required. Equality holds for $A=k$ with all transgressions zero.

**Corollary 1.2.** Every closed orientable manifold admitting an almost-free action of $T^5$ has total rational Betti number at least 32 on each component. The same bound holds for every connected finite CW complex with rational Poincaré duality admitting an almost-free action of $T^5$. More generally, the [manuscript](main.tex) treats connected rational Poincaré duality spaces with a rational Borel model whose cohomology is connected and finite-dimensional. The pullback over $BT^5$ requires no simple connectivity or nilpotence of the space. The bound also applies to the Poincaré duality fiber of a relative Sullivan algebra over the five degree-two parameters with connected finite-dimensional total cohomology.

The proof uses two kernel bundles on punctured affine five-space. In odd formal dimension, a primitive exterior class forces a symplectic bundle to have rank at least 12 when the base has odd cohomology. In even formal dimension, a partial trace forces five primitives in the only possible smaller case. Their pair products and the unit would require pairing rank at least eight, while a four-form on five generators permits at most six.

### What the differential alone forces

**Theorem 1.3.** Let $S=k[t_1,\ldots,t_5]$ have positive even weights, and let $(F,\delta)$ be a finite graded free differential $S$-module over a field of characteristic zero. Assume $\delta$ has degree one, its entries lie in $\mathfrak m=(t_1,\ldots,t_5)$, and $0<\dim_k H(F)<\infty$. The generator degrees range from $0$ to $D$ with both endpoints attained. On punctured affine five-space let $Y=\ker\delta_0$ and $X=\ker\delta_1$ have ranks $a$ and $b$. Then $h=\dim_k(F/\mathfrak m F)=2(a+b)$. These estimates require no product.

| Top generator degree | Even kernel $a$ | Odd kernel $b$ | Lower bound for $h$ |
|---|---:|---:|---:|
| Even $D$ | $\ge 7$ | $\ge 7$ | 28 |
| Odd $D$ | $\ge 6$ | $\ge 7$ | 26 |

For odd $D$ and $b=7$, Theorem 1.3 also bounds the degree of $\det X$ from both ends of the flag. The key step detects a fourth cohomology class below degree $-4$ by a free coordinate. The degree bound applies to the kernel of the ambient map.

### Principal extensions and finite CW complexes

**Theorem 1.4 and Corollary 1.5.** For the principal extension above, connectedness is no longer imposed. The only assumption on the cohomology of the base is $0<\dim_k H(A)<\infty$. Put $M=H^{\mathrm{even}}(A)$, $N=H^{\mathrm{odd}}(A)$, $\ell=\max\deg H(A)$ and $D=\max\deg H(C)=\ell+\sum_i w_i-5$. The free model has $h=\dim_k H(C)$. For an almost-free $T^5$-action on a nonempty finite CW complex $Z$, take $h$ to be the total rational Betti number and $D=\max\deg H^\ast(Z;\mathbb Q)$.

| Hypothesis | Lower bound for $h$ |
|---|---:|
| Every $D$ | 28 |
| Even $D$ or $D\le 16$ | 30 |
| $D\le 14$ | 32 |
| $N=0$ in the algebraic model | 32 |

The same numerical bounds for $Z$ hold over every prime field by the universal coefficient theorem. The degree $D$ remains the rational top degree.

For odd $D$, a top row of the product induces an alternating form on $X$ of generic rank at least eight. For even $D$, the top boundary splits a line from $X$, and a seven-input alternation excludes a rank-six complement below $32$. After removing any split sum of boundary lines, the remainder $T$ has rank at least six if $N\ne0$, and at least $4+p$ for a nonzero product of $p$ odd base classes.

**Theorem 1.6.** Write $I=\operatorname{ann}_S(1\in H(A))$, let $B_i$ be the entry ideal of $\delta_i$, and put $B=B_0+B_1$. Each of the following suffices for $h\ge32$.

- $B_0\subseteq\overline I$, the integral closure of $I$.
- A homogeneous relation $0\ne f=\sum_i g_i t_i\in I$ with homogeneous decomposition admits a homogeneous primitive $y\in A^{|f|-1}$ with $dy=f(a)$ such that multiplication by $[y-\sum_i g_i(a)e_i]$ on $H(C)$ has equal kernel and image. The proof descends to $S/(f)$.
- $I\not\subseteq\mathfrak m B$.
- $A$ has the square-zero summand of Theorem 1.6(iv). More precisely, $A=B_{\rm alg}\oplus Ov$ with $(Ov)^2=0$, where $H(B_{\rm alg})$ is finite and has a perfect product pairing to a homogeneous functional. The quotient $O=B_{\rm alg}/K$ has nonzero finite cohomology concentrated in even degrees, and $dv=f$ is closed of positive even degree with $Kf=0$. The five classes come from $B_{\rm alg}$ and $f$ becomes exact in its five-letter extension.

If $h<32$, then $a<b$ and every nonconstant discrete valuation arc centered at the origin satisfies $\nu(B_0)<\nu(I)$.

**Theorem 1.7.** The following pairs remain possible below 32. The theorem gives necessary conditions for their occurrence.

| Total $h$ | Even $D$ | Odd $D$ |
|---|---|---|
| 28 | None | $(6,8)$ with $D\ge17$ |
| 30 | $(7,8)$ with $D\ge16$ | $(6,9)$ or $(7,8)$ with $D\ge15$ |

At $28$ the bottom and top are unique. Both the flag and its shifted dual have exactly one even cycle reduction up to scalars and no odd edge. The uniqueness of the even edge on each side also holds for $(6,9)$.

At $28$, for every nonzero top vector $v$, the ideal $I_v$ of the coordinates of $\delta v$ satisfies $I\subsetneq B_0\subseteq I_v$ and $B_0\not\subseteq\overline I$. The Pfaffian is nonconstant, so $\det X=L_s$ with $s>4w$, where $w=D+1$ and $L_j$ is a free line generated in degree $j$.

At $28$ the least odd generator degrees $d,d'$ of the flag and its shifted dual have equal multiplicities. All nonzero entries of $\delta_0$ have degree at least $d'+1$, and the even kernel remaining after removing the bottom and the top boundary satisfies $\det T_Y=L_{2w+d-d'}$. Changing the weights to two gives $d\ge3$, $d\ge d'$ and $d+d'+4\le D-5$. The unrestricted bound of $32$ without duality remains open here.

### Higher ranks

**Theorem 1.8.** Write $M=H^{\mathrm{even}}(A)$. For $r\ge5$ put $s_r=\lfloor(r-1)/2\rfloor$. The remainder has rank at least $3s_r$ for even $r$, and for odd $r$ when $N\ne0$. At equality the trace identities hold with $3s_r$ in place of six, on $M$ for even $r$ and on $N$ for odd $r$. The following are lower bounds for $h$.

| Hypothesis | Odd $r$ | Even $r$ |
|---|---:|---:|
| Poincaré duality, even $D$ | $6r+2$ | $6r-4$ |
| Poincaré duality, odd $D$ and $N\ne0$ | $4r+12$ | $4r+8$ |
| $N=0$, with or without duality | $2^r$ | $2^r$ |

## Reproducing the finite calculations

The [companion verifier](verify_toral_rank_five_pd.py) uses Python 3.8 or later and the standard library. Run any of the following from the repository root.

```sh
python3 -W error -I -B verify_toral_rank_five_pd.py
python3 -W error -I -B -O verify_toral_rank_five_pd.py
python3 -W error -I -B verify_toral_rank_five_pd.py --mode primary
python3 -W error -I -B verify_toral_rank_five_pd.py --mode independent
```

The default invocation runs both calculations and compares the complete reports as compact ASCII JSON with sorted keys. Each explicit mode runs one calculation. All four commands print the same summary ending in **PASS**. The canonical report contains **188,369 bytes** and has SHA-256 `6a4d87360e47d0f8fe65d4ad6576a90a0f5d11a591d0acbaefcdcf92331730f4`.

The **266 named negative controls** are mutation tests of the acceptance predicates. Each tests acceptance of a computed value, rejection of a prescribed perturbation with the exact diagnostic, and acceptance after restoration. The checks remain active under optimization. Both calculations use the same input arrays and mathematical bounds.

### Signed filtration

The three arrays satisfy 85, 85 and 100 arrow inequalities. One calculation follows the arrows forward and uses the deletion formula. The other works back from the target cells, enumerates partitions and parameterizes the tuples by total edge and column counts. They check monotonicity for $1\le G\le7$, $0\le r\le5G$.

For $L=D-5=9$, let $x$ and $t$ be the base cohomology dimensions in degrees eight and nine after the weight change. The transpose of $(6,1)\to(8,0)$ sends a single dual degree-one class $y$ to $(t_i y)_{i=1}^5$. If $k_0$ is the common kernel dimension, the rank is $x-k_0$ and Section 16 proves $4k_0+t\le b$. The primary calculation debits $\max(0,x-\lfloor(b-t)/4\rfloor)$. The independent calculation enumerates the integers $0\le k\le x$ with $4k+t\le b$ and subtracts the largest from $x$. Each unit of rank adds 130 to the margin.

Both calculations check every debit against the target dimension $x$ and the kernel bound. For $(a,b)=(8,7)$ and $(g,u,v,r,x,t)=(1,0,0,0,3,3)$ the debit is two. The controls reject four for exceeding the target and one for allowing too large a kernel.

| Rank pair | Tuples at $L\le 8$ | Minimum | Tuples at $L=9$ | Minimum |
|---|---:|---:|---:|---:|
| $(6,8)$ | 364 | 488 | — | — |
| $(6,9)$ | 451 | 103 | — | — |
| $(7,8)$ | 755 | 202 | 592 | 429 |
| $(7,7)$, relaxed | 82 | 1,554 | 345 | 1,504 |
| $(8,7)$, relaxed | 170 | 1,509 | 855 | 229 |

The principal ranges have 1,570 and 592 tuples with minima 103 and 429. Including the relaxed cases before the line obstruction gives 1,822 and 1,792 tuples with minima 103 and 229. All final margins are strictly positive. Omitting the extra debit at $L=9$ gives minima 299, 1,374 and $-31$ for $(7,8)$, $(7,7)$ and $(8,7)$, respectively.

### Other calculations

| Calculation | Coverage |
|---|---|
| Čech and product signs | 56 negative supports in each of the ordinary and augmented complexes, 32,040 sign tests, 720 partial trace permutations, 1,116 determinant tests and 1,296 elementary matrix tests |
| Frame and ternary trees | Frame sum 360, six insertion positions and 1, 3, 24, 330, 6,552 trees for $s=1,\ldots,5$ among 1, 6, 72, 1,320, 32,760 placements. Dimension comparisons cover ranks 5 through 100 |
| Pairings | 5,460 commutator tests through rank 12, contraction rank 495 in dimension 924, 243 four-forms, ten independent tensors and 30 unit-row checks |
| Projective and Koszul examples | Four Chern rows, 37 Euler twists, 243 weight profiles, 243 monomial complete intersections, 800 contraction and 5,120 pairing sign comparisons |
| Ordered classes and alternating forms | Cup corrections and 91 degree choices, 224 rows of degree comparisons, six rank lists, zero errors at ranks 2, 4 and 6, all 70 complementary terms at rank 8 with standard and unequal pair coefficients. The four-variable comparison in the odd rows is a numerical gap check of $4w_4-3w_4=w_4>0$ |
| Alternation and descent | Connected sums $-48$, $360$ and $720$ over 5,880 permutations. The second seven-input calculation gives $-2880$ and $144$. There are 625 plane tests, 31 nilpotent strings and valuation profiles for $(6,8),(7,7),(7,8)$ |
| Diagonal Tor and square filtrations | The program computes the dimensions of both flip eigenspaces of diagonal Tor for four modules of lengths 1, 2, 2, 3 and their duals. Substituting these dimensions into (59) at ranks 6, 8 and 12 checks consistency with (57). The square filtrations are tested on 48 split strands |
| Rank eight and degree 15 | 1,495 determinant shifts, ten missing bivectors and six pair products plus the unit. For $(d,d')=(3,1),(5,1),(3,3)$ the 5, 5 and 3 comparisons have minimum gaps 2, 19 and 5 |
| Principal example and cones | Page dimensions 768, 488 and 440, the second differential, seven Jordan ranks, the square-zero example and two-copy rank upper bounds 16, 12, 7, 2 and 1. The bound 7 in exterior degree three is coarse |
| Additional examples | 132 finite CDGA runs (126 distinct), 106 mixed with detected failure of duality (102 distinct), 78 with strict page loss (76 distinct), 20 truncated exterior examples and one polynomial quotient |
| Two- and three-copy modules | 2,109 and 12,716 unweighted lists, respectively. The 2,036 two-copy pencils use only parity and admit uniform letter degree 3 with a jump of 7. The 24,420 weighted three-copy tests use letter degrees $(3,3,3,3,7)$ with shifts of 7 and 14 |

Section 19 describes the scope of the calculations. The manuscript proves the bundle and cohomology arguments and the reduction to the finite counts. No proof assistant is used.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
