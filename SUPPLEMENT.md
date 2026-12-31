# An additional bound from a two-component cubic

**Verification scope.** This supplement is a mathematical proof. It uses a standard result on the real points of a cubic and is outside the Lean verification. The [cyclic proofs](PROOF.md) are independent of this supplement.

**Proposition.** For every $n\ge31$ there are $n$ points in the real plane with no four collinear and no ordinary $K_4$, determining at least

$$
\frac{13}{68}n^2+n-69
$$

ordinary lines. The coefficient is larger than $4/23$. The construction combines the triangle-free set from [Daniel Seijo's project, Theorem 3 and §7](https://github.com/palmentropyc/erdos-960/blob/4bdc13edde97ed24f1b3f1d46151c5f35f1089e2/PROOF.md#L204-L214) with the [independent class in §3](PROOF.md#3-adding-an-independent-class-of-adjustable-size). We include the triangle argument to make the dependence explicit.

## The real plane model

Use the projective closure of $y^2=x^3-x$ with the flex $[0:1:0]$ as origin. The polynomial has three distinct roots. The projective point at infinity is smooth with tangent the line at infinity, meeting it with multiplicity three. The real curve has an oval over $[-1,0]$ and a second component over $[1,\infty)$ closed through the flex.

By the group law and the classification in [Green and Tao, *On Sets Defining Few Ordinary Lines*, pp. 15–17, Theorem 2.5](https://arxiv.org/pdf/1208.4714v3#page=15), this real group is isomorphic to $(\mathbb R/\mathbb Z)\times\mathbb Z/2$. Distinct points are collinear exactly when their sum vanishes. Use the finite subgroup $\mathbb Z/(4N)\times\mathbb Z/2$ obtained by sending the first coordinate $j$ to $j/(4N)$ modulo one. A projective line avoiding this finite set can serve as the new line at infinity. In the resulting real affine plane the incidences are unchanged. A pair has at most one possible third point.

## A triangle-free set

Choose $N$ nearest to $9n/34$ among positive integers congruent to $2$ or $4$ modulo six. The gap between successive choices is at most four, so $|N-9n/34|\le2$. For $n\ge31$ we have $n/5\le9n/34-2$ and $9n/34+2\le n/3$. Hence $L=n-3N$ satisfies $0\le L\le2N$.

In this finite group put

$$
H=\{(4j,0)\},\qquad U=\{(4j+2,0)\},\qquad V=\{(4j,1)\},
\qquad B=H\cup U\cup V
$$

where $0\le j<N$. Negative doubles of all three classes lie in $H$. For any two points of $B$, their third index lies in $B$ unless the pair joins $U$ to $V$. All $N^2$ such pairs are ordinary. The remaining edges are exactly the tangent pairs $\{x,-2x\}$ for $x\in B$ with $3x\ne0$. The whole group has order $8N$ coprime to three. Thus only the origin fails this condition, and the $3N-1$ pairs are distinct because a reversal would require $4x=x$.

Inside $H$ a triangle would need three directed edges of the map $x\mapsto-2x$. Each vertex can emit at most one, so this would be a three-cycle. It would give $9x=0$, forcing $x=0$, which is fixed. Every vertex of $U\cup V$ has exactly one neighbour in $H$. For a vertex in $U$ the first coordinate of that neighbour is $4$ modulo eight, and for one in $V$ it is $0$ modulo eight. This comparison is valid since $N$ is even. No triangle can use two vertices of $H$, or a vertex of $H$ and one each of $U,V$. The remaining graph on $U\cup V$ is bipartite. This proves triangle exclusion.

## Extending to every size

Let $D$ be the subgroup with even first coordinate. Choose any $L$ points $C$ with odd first coordinate and second coordinate zero. There are $2N$ choices of point available. The set $B$ lies in $D$, while $C$ lies outside it and $-C-C\subseteq H\cup U$. The counting principle in §3 applies with subgroup $D$. The ordinary graph on $B$ remains unchanged, $C$ is independent, and each new vertex has $3N-L+1$ neighbours in $B$. A four-clique would therefore contain a triangle in $B$.

The number of ordinary lines is

$$
\begin{aligned}
N^2+3N-1+L(3N-L+1)
&=\frac{13}{68}n^2+n-1-17\left(N-\frac{9n}{34}\right)^2\\
&\ge \frac{13}{68}n^2+n-69.
\end{aligned}
$$

This proves the proposition. Further prior work and limits of the comparison are recorded in [the project description](README.md#attribution-and-scope).
