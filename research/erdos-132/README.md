# Rare distances in dense lattice-convex sets

Research note for Erdős Problem 132. Results recorded in November 2026.

A distance in a set of $N$ points is rare if it occurs in at least one and at most $N$ unordered pairs. This note proves a lower bound of order $N/(\log N)^{5/3}$ for dense lattice-convex sets. For large dilates of a fixed convex polygon, the lower bound is of order $N/(\log N)^{4/3}$. The unrestricted planar problem remains open.

## The question and the idea

Erdős Problem 132 asks, in part, whether the number of rare distances
must grow without bound as the number of points grows [[1]](#references).
Clemen, Dumitrescu and Liu prove the existence of a second rare distance
under several geometric hypotheses [[2]](#references). Convex-layer arguments
also give growth for point sets with diameter $O(\sqrt N)$ and fixed
minimum separation [[3]](#references). We obtain a sharper count for the lattice
sets below.

For example, a $6\times 6$ grid has $36$ points. A pair at distance
$\sqrt{41}$ must differ by $4$ in one coordinate and $5$ in the other.
There are eight such unordered pairs, so $\sqrt{41}$ is rare. Long
displacements like these have few places to fit. In a general lattice
set, however, many different displacement vectors can have the same
length. The proof counts those equal-length vectors separately.

The square grid has $\Theta(N/\sqrt{\log N})$ distinct distances in
total, by the classical count of sums of two squares [[4]](#references). This also
bounds the number of rare distances from above for that example.

**Theorem 1**. Fix $\rho>0$. Let $P\subset\mathbb Z^2$ be a finite set
with $N$ points and diameter $D$. Suppose that

```math
P=\operatorname{conv}(P)\cap\mathbb Z^2
 \qquad\text{and}\qquad
 N\ge \rho D^2 .
```

For all sufficiently large $N$, at least
$c_\rho N/(\log N)^{5/3}$ distinct positive distances are realised by at
most $N$ unordered pairs from $P$, where $c_\rho>0$ depends only on
$\rho$.

**Theorem 2**. Let $K\subset\mathbb R^2$ be a fixed convex polygon with
nonempty interior, and put $P_t=(tK)\cap\mathbb Z^2$ and $N_t=|P_t|$.
For all sufficiently large $t$, at least $c_K N_t/(\log N_t)^{4/3}$
distinct positive distances are realised by at most $N_t$ unordered
pairs from $P_t$, where $c_K>0$ depends only on $K$.

Here $|x|$ denotes the Euclidean length of a vector and $|P|$ the number
of elements of a set. The notation $A\ll B$ means $A\le C B$ for an
absolute constant $C$. A subscript on $\ll$ indicates that the constant
may depend on that parameter. All logarithms are natural.

## Counting equal-length vectors in a small disk

Let $J(a,b)=(-b,a)$, the rotation through $90^\circ$. If two integer
vectors $u,w$ have the same length, the Pythagorean identity takes the
form 

```math
(u-w)\cdot(u+w)=0.
```

If $u\ne w$, divide the coordinates of $u-w$
by their greatest common divisor to obtain a primitive integer vector
$a$. Thus $u-w=g a$ with $g$ a positive integer. Because $u+w$ is an
integer vector perpendicular to $a$, it equals $h Ja$ for an integer
$h$. The last assertion follows by dividing the relation
$a_1(u+w)_1=-a_2(u+w)_2$ using the coprimality of $a_1,a_2$, and follows
directly when a coordinate of $a$ is zero. Therefore 

```math
2u=g a+h Ja,\qquad 2w=-g a+h Ja,\qquad
 2|u|=|a|\sqrt{g^2+h^2}.\tag{1}
```

In particular, if $|u|$ is at most $2D$, at
least one of the integer vectors $a$ and $(g,h)$ has length at most
$2\sqrt D$. This lets us count pairs by fixing a short vector first.

**Lemma 1**. Let $D\ge2$, $0<\delta\le 1/8$, and $|z|=D$. Put
$B=B(z,\delta D)$ and $\mathcal L=\log(2D)$. The number of ordered pairs
of integer vectors $u,w$ with $u\in B$ and $|u|=|w|$ is

```math
\ll \delta^2 D^2\mathcal L+D.
```

The number with both $u,w\in B$ and
$|u|=|w|$ is 

```math
\ll \delta^2D^2(1+\delta\mathcal L)+\delta D+\sqrt D .
```

Both bounds are uniform in the direction of $z$.

**Proof.**
*Proof.* A disk of radius $R$ contains $O(1+R^2)$ lattice points, since
disjoint unit squares centred at those points fit in a disk of radius
$R+1$. More generally, a rectangle with side lengths $L_1,L_2$, in any
orientation, contains $O((1+L_1)(1+L_2))$ lattice points by the same
unit-square argument.

In (1), fixing $a$ gives a similarity from $(g,h)$ to
$u$, scaling lengths by $|a|/2$. Fixing $(g,h)$ instead gives a
similarity from $a$ to $u$, scaling lengths by $\sqrt{g^2+h^2}/2$. In
either case, a fixed first vector of length between $R$ and $2R$ allows
at most $O(1+(\delta D/R)^2)$ choices of the other vector, because $u$
lies in $B$. We may drop primitivity and parity restrictions when
counting an upper bound. The formula reconstructs the ordered pair from
the two vectors.

Count the first vector in the ranges $R\le|\cdot|<2R$, taking
$R=1,2,4,\ldots$ up to $2\sqrt D$. For the first bound there are at most
$O(R^2)$ lattice points in each range. The term $R^2(\delta D/R)^2$ is
constant in $R$, and there are $O(\mathcal L)$ ranges. The terms $R^2$
sum to $O(D)$. Count both choices of which vector is fixed first and add
the $O(1+\delta^2D^2)$ diagonal pairs $u=w$.

For the second bound, $u+w$ is within $2\delta D$ of $2z$, while
$|u-w|\le2\delta D$. Thus $Ja$ is parallel to a vector whose angle with
$z$, up to sign, is $O(\delta)$. Also $g/|h|=|u-w|/|u+w|\ll\delta$, and
$h\ne0$. In either case, the possible first vectors are within angle
$O(\delta)$ of a fixed line through the origin. Inside a disk of radius
$2R$ these lie in a rectangle of length $O(R)$ and width $O(\delta R)$.
Thus there are $O(\delta R^2+R)$ possibilities per range. Multiplying by
$O(1+(\delta D/R)^2)$ and summing gives

```math
O\!\left(\delta^2D^2\sum_R(\delta+R^{-1})+\sum_R(\delta R^2+R)\right)
 =O\!\left(\delta^2D^2(1+\delta\mathcal L)+\delta D+\sqrt D\right).
```

The diagonal pairs obey the same bound. ◻

## Dense portions of convex sets

**Proof.**
*Proof of Theorem 1.* Choose diameter endpoints $p,q\in P$, and let
$z=q-p$. We first show that a small disk around $q$ contains many points
of $P$. Write $C=\operatorname{conv}(P)$. The diameter of $C$ equals
$D$, since distances between convex combinations of points of $P$ are at
most $D$ by the triangle inequality. The projection of $P$ onto the line
through $p,q$ is contained in the segment $pq$, since extending past
either endpoint would give a distance larger than $D$. If the maximum
distance of a point of $P$ from that line is $H$, the rectangle bound
from the proof of Lemma 1 gives 

```math
N\ll (1+D)(1+H).
```

As $N\ge\rho D^2$, for
sufficiently large $D$ we obtain $H\gg_\rho D$. A triangle with base
$pq$ and a vertex at height $H$ lies in $C$. Each of its three altitudes
is at least $H$, because all three sides have length at most $D$. Its
centroid is one third of each altitude away from the corresponding side,
so $C$ contains a disk of radius $H/3$.

The scaled copy $q+\delta(C-q)$ lies in $C\cap B(q,\delta D)$. It
contains a disk of radius $\gg_\rho \delta D$. When $\delta D$ is
sufficiently large, this disk contains $\gg_\rho\delta^2D^2$ lattice
points, as is seen by placing an axis-aligned square inside it. These
points belong to $P$ by lattice convexity. With $B=B(z,\delta D)$,
define the set of vectors 

```math
V=\{x-p:x\in P\}\cap B,\qquad |V|\gg_\rho\delta^2D^2.\tag{2}
```

For a vector $w\in\mathbb Z^2$ with $(1-\delta)D\le |w|\le D$, consider
the set of possible starting points 

```math
S_w=\{x\in P:x+w\in P\}.
```

Its
width in the direction of $w$ is at most $D-|w|$. For any $x,y\in S_w$,
both vectors $w+(x-y)$ and $w-(x-y)$ are differences of points of $P$,
so both have length at most $D$. Averaging their squared lengths gives
$|w|^2+|x-y|^2\le D^2$. Thus $S_w$ fits in a rectangle with sides at
most $\delta D$ and $\sqrt{2\delta}D$. The lattice rectangle bound
yields 

```math
|S_w|\ll \delta^{3/2}D^2\qquad(\delta D\ge1).\tag{3}
```

For a positive integer $s$, let $r(s)$ be the number of integer vectors
$w$ with $|w|^2=s$, and let $v(s)$ count the vectors in $V$ with that
squared length. For $v(s)>0$, the distance $\sqrt s$ is realised in $P$
and lies between $(1-\delta)D$ and $D$. By
(3), its unordered multiplicity is at most
$C_0\delta^{3/2}D^2r(s)$ for an absolute $C_0$. In particular it is rare
whenever $r(s)\le T$, where 

```math
T=\frac{\rho}{C_0\delta^{3/2}}.
```

The
first bound in Lemma 1 gives 

```math
\sum_{s:r(s)>T}v(s)
 \le \frac1T\sum_s v(s)r(s)
 \ll_\rho \delta^{7/2}D^2\mathcal L+\delta^{3/2}D .\tag{4}
```

Set
$\delta=\kappa_\rho\mathcal L^{-2/3}$, with a sufficiently small fixed
$\kappa_\rho>0$. The right side of
(4), divided by $\delta^2D^2$, is bounded by a
constant depending on $\rho$ times
$\kappa_\rho^{3/2}+\delta^{-1/2}D^{-1}$. By first choosing $\kappa_\rho$
small and then taking $D$ sufficiently large, at least half of the
vectors in (2) remain.

Let $G$ be the number of their distinct squared lengths. Cauchy--Schwarz
says that $m$ objects split into $G$ classes must give at least $m^2/G$
ordered pairs in the same class. Here $m\gg_\rho\delta^2D^2$. The second
bound of Lemma 1 bounds the number of such pairs by
$O(\delta^2D^2(1+\delta\mathcal L))$, since the other terms are smaller
for the chosen $\delta$ and large $D$. Consequently

```math
G\gg_\rho \frac{\delta^2D^2}{1+\delta\mathcal L}
 \gg_\rho \frac{D^2}{\mathcal L^{5/3}} .
```

The rectangle bound also
gives $N\ll D^2$ for large $D$, so $D^2$ and $N$ are comparable with
constants depending on $\rho$, as are $\mathcal L$ and $\log N$. All the
$G$ distances are rare. ◻

## The improvement for polygons

For a fixed polygon, any nearly diametral pair has both endpoints near
vertices. The following form gives the needed scale.

**Lemma 2**. Let $K$ be as in
Theorem 2.
Write $Q=tK$, $D=\operatorname{diam}(Q)$. If $x,y\in Q$ satisfy
$|y-x|\ge(1-\delta)D$, then $x,y$ lie within $C_K\delta D$ of the
respective endpoints of some ordered vertex pair of length $D$, for all
sufficiently small $\delta>0$ depending on $K$.

**Proof.**
*Proof.* Let $p_i$ be the vertices of $Q$. Write $x=\sum_i a_i p_i$ and
$y=\sum_j b_j p_j$, with both weight lists nonnegative and summing to
one. Then $w=y-x=\sum_{i,j}a_i b_j(p_j-p_i)$. Group equal vertex
differences to obtain $w=\sum_k \lambda_k d_k$, with $d_k$ distinct.
Expanding squares gives 

```math
D^2-|w|^2
 =\sum_k\lambda_k(D^2-|d_k|^2)
  +\sum_{k<l}\lambda_k\lambda_l|d_k-d_l|^2.\tag{5}
```

Both sums are nonnegative,
and the left side is at most $2\delta D^2$. The distinct $d_k$ are
separated by at least $c_K D$ for some $c_K>0$ independent of $t$. A
weight $\lambda_*$ of largest size is at least the reciprocal of the
number of distinct differences. The terms pairing $d_*$ with the other
differences in the second sum then give $1-\lambda_*\ll_K\delta$. For
sufficiently small $\delta$, the first sum implies $|d_*|=D$, since the
nonmaximal vertex lengths have a fixed positive relative gap below $D$.

A vector $d_*$ of length $D$ can come from only one ordered vertex pair
$(p_i,p_j)$. Two different starting points separated by a nonzero vector
$e$ would give cross displacements $d_*+e$ and $d_*-e$, whose average
squared length is $D^2+|e|^2>D^2$. It follows that $a_i b_j=\lambda_*$.
Hence $1-a_i$ and $1-b_j$ are each $O_K(\delta)$. Since the diameter of
$Q$ is $D$, the original convex combinations give
$|x-p_i|,|y-p_j|\ll_K\delta D$. ◻

**Proof.**
*Proof of Theorem 2.* Continue to write $Q=tK$ and
$D=\operatorname{diam}(Q)$. The inscribed disk in $K$ and the lattice
disk bound show that $N_t$ is comparable to $D^2$, with constants
depending on $K$. Choose a diameter vertex pair $(p,q)$. There is a
point $p'\in P_t$ a bounded distance from $p$, with the bound depending
only on $K$. Indeed, the copy $p+(A/D)(Q-p)$ lies in $Q\cap B(p,A)$, and
contains a disk of fixed radius at least two if the constant $A$ is
chosen large enough. Such a disk contains a lattice point. Likewise
$q+(\delta/2)(Q-q)$ contains $\gg_K\delta^2D^2$ lattice points for large
$\delta D$. Their displacements from $p'$ form a set
$V\subset B(q-p,\delta D)$ of that size, since $|p-p'|\le A$ and
$A\le \delta D/2$ for large $D$. All these displacements have length at
least $(1-\delta)D$.

By Lemma 2, all realised displacements of length at least
$(1-\delta)D$ belong to a union of a fixed number of disks $B_i$ of
radius $C_K'\delta D$ centred at vertex differences of length $D$. For
any fixed such displacement, the starting point belongs to one of a
fixed number of disks of radius $C_K\delta D$ around vertices, so there
are $O_K(\delta^2D^2)$ choices. Let $r_i(s)$ be the number of integer
vectors in $B_i$ with squared length $s$. The multiplicity of $\sqrt s$
for lengths represented by $V$ is therefore at most
$O_K(\delta^2D^2)\sum_i r_i(s)$.

For $\delta$ small enough, apply the second bound in
Lemma 1 to
each $B_i$ with its enlarged radius, and to the disk $B(q-p,\delta D)$.
For $\delta=\kappa_K \mathcal L^{-1/3}$, with $\kappa_K>0$ fixed, all
these bounds are $O_K(\delta^2D^2(1+\delta\mathcal L))$ as $D$ grows. If
$v(s)$ counts the vectors of $V$ of squared length $s$, Cauchy--Schwarz
consequently gives 

```math
\sum_s v(s)\sum_i r_i(s)
 \le\sum_i\left(\left(\sum_s v(s)^2\right)
                \left(\sum_s r_i(s)^2\right)\right)^{1/2}
 \ll_K\delta^2D^2(1+\delta\mathcal L).
```

Since $N_t\gg_K D^2$, every
length represented by $V$ is rare if $\sum_i r_i(s)\le c_K'\delta^{-2}$
for a sufficiently small $c_K'>0$. The number of vectors in $V$ lost by
imposing this condition is $O_K(\delta^4D^2(1+\delta\mathcal L))$.
Dividing by $\delta^2D^2$ gives $O_K(\delta^2+\kappa_K^3)$. Choose
$\kappa_K$ small enough that for large $D$ at least half of $V$ remains.
By Cauchy--Schwarz and the bound for $\sum_s v(s)^2$, these remaining
vectors give 

```math
\gg_K\frac{\delta^2D^2}{1+\delta\mathcal L}
 \gg_K\frac{D^2}{\mathcal L^{4/3}}
 \gg_K\frac{N_t}{(\log N_t)^{4/3}}
```

 distinct rare distances. ◻

## Distances with sublinear multiplicity

The same proof gives distances occurring in at most $N/\sqrt{\log N}$
unordered pairs. In Theorem 1, reduce $T$ by a factor comparable to
$\mathcal L^{1/2}$ and take $\delta=\kappa_\rho\mathcal L^{-1}$. The
ratio of discarded vectors to $\delta^2D^2$ is then
$O_\rho(\kappa_\rho^{3/2})+o(1)$, and the count of remaining lengths is
$\gg_\rho N/(\log N)^2$. In
Theorem 2,
reduce $c_K'\delta^{-2}$ by the same factor and take
$\delta=\kappa_K\mathcal L^{-1/2}$. The discarded proportion is
$O_K(\kappa_K^3)+o(1)$, and the count is $\gg_K N_t/(\log N_t)^{3/2}$.
The constants in the reduced cutoffs may absorb the comparison between
$\mathcal L$ and $\log N$.

## Lean verification

The [square-grid example](Rare_Distances_Square_Grid.lean) verifies a separate explicit bound. In ${0,ldots,L}^2$, at least $J+1$ distances are rare whenever $16J^2<2L$. In particular the number of rare distances grows without bound along square grids. This file works with squared integer distances and counts ordered pairs, using twice the allowed unordered multiplicity as the cutoff.

The [core lemmas](Rare_Distances_Core_Lemmas.lean) verify the integer factorization in (1) and the cross-displacement inequality used for (3). Both files passed Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit. The large-dilate logarithmic bounds above are given by the written proofs.

## References

1. T. F. Bloom, [Erdős Problems, Problem 132](https://www.erdosproblems.com/132).
2. F. C. Clemen, A. Dumitrescu and D. Liu, [On multiplicities of interpoint distances](https://doi.org/10.1007/s10474-025-01562-y), Acta Math. Hungar. 177 (2025), 231–245.
3. [Convex-layer reduction and obstructions to unrestricted arguments](https://erdosproblems.ai/wiki/research/erdos_132/layers_and_obstructions), Erdős Problems research notes.
4. L. Guth and N. H. Katz, [On the Erdős distinct distances problem in the plane](https://doi.org/10.4007/annals.2015.181.1.2), Ann. of Math. 181 (2015), 155–190.
