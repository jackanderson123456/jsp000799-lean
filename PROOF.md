# Point sets with many ordinary lines

In a finite plane set $P$, call a line ordinary if it contains exactly two points of $P$. Join the two points in a graph on $P$. Different edges give different ordinary lines. Write $F_{r,k}(n)$ for the greatest possible number of edges when $n\ge r$, no $k$ points are collinear and the graph contains no $K_r$. The least nonnegative threshold forcing a $K_r$ is $F_{r,k}(n)+1$ whenever a feasible set exists.

We construct point sets with no four collinear. The following table gives lower bounds for the number of ordinary lines.

| Forbidden graph | Number of points | Lower bound |
| --- | --- | --- |
| $K_3$ | $n\ge30$ | $(n^2-28n)/12$ |
| $K_4$ | $n\ge25$ | $4n^2/23+n-363/23$ |
| $K_4$ | $n>0$, $9\mid n$ | $2n^2/9+n$ |

Each row excludes every larger clique as well. [All three constructions](Ordinary/Bounds.lean) and [the threshold statements](Ordinary.lean) are proved in Lean. An additional argument for the second row using a two-component cubic appears in [a separate mathematical supplement](SUPPLEMENT.md).

## 1. A cyclic model

For a positive integer $M$, represent an index $i$ modulo $M$ by $0\le i<M$. Put $a=\pi i/M$, $t=\pi/(2M)$ and $D(a)=\sin(a+t)$. Use the point

$$
P_i=\frac{(\sin a,\sin^3 a)}{D(a)}.
$$

The denominator is positive. The difference of two first coordinates has numerator $\sin t\sin(a-b)$ over the product of the denominators, proving injectivity. For three indices the collinearity determinant, multiplied by the three denominators, becomes

$$
\det[(\sin a,\sin^3 a,D(a))]_{a,b,c}
=\sin t\,\sin(a+b+c)\sin(a-b)\sin(b-c)\sin(c-a).
$$

Indeed, subtract $\cos t$ times the first column from the third and extract $\sin t$. Expansion along the second column gives $\sum_{\rm cyc}\sin^3 a\sin(c-b)$. Multiplying each summand by $(\sin^2 b+\cos^2 b)(\sin^2 c+\cos^2 c)$ and expanding the addition formulas gives the product above. See the [checked identity](Ordinary/Curve.lean).

Thus three distinct points are collinear if and only if their indices sum to zero. A fixed pair has at most one further point on its line. In an index set $X$ two distinct indices $x,y$ form an ordinary edge exactly when

$$
-(x+y)\notin X\quad\text{or}\quad -(x+y)\in\{x,y\}.
$$

The last alternatives give tangent pairs $\{u,-2u\}$. The [plane realization](Ordinary/Plane.lean) checks the edge rule in the entire chosen set and divides the ordered count by two.

## 2. Six classes and a small remainder

This is the [Alexeev–Putterman–Sawhney–Sellke–Valiant construction](https://arxiv.org/pdf/2604.06609#page=3) with an explicit count of tangents. Write $n=6m+s$ with $0\le s\le5$ and $m\ge5$. In the group of order $7m$, take all six nonzero residue classes modulo seven. In the zero class add $7T$ for an $s$-element set $T$ modulo $m$.

If $s\le2$ take any such $T$. Otherwise use $\{0,2,-2\}$ and $s-3$ elements of $\{1,-1\}$. The five choices are distinct. The triple contributes no ordinary edge inside it. If both extra indices occur their third index is zero, so they also give no edge. This proves triangle exclusion inside the padding.

Between zero and a nonzero residue $a$, the third class $-a$ is present and different from both. Inside the six classes edges can only join opposite classes or be tangent pairs. Both kinds cross the partition $\{1,2,4\}$ and $\{3,5,6\}$. Thus there is no ordinary triangle.

For each vertex of a full class at least $m-s$ opposite partners remain ordinary, since each added point forbids at most one. All $6m$ tangent pairs are distinct, because reversal would force $4x=x$, impossible in a nonzero class modulo seven. They are separate from the opposite pairs. The total is at least $3m(m-s+2)$. Twelve times this count exceeds or equals $n^2-28n$ by $48m(5-s)+s(28-s)$.

It follows for $n\ge72$ that the least forcing threshold for every $r\ge3,k\ge4$ is strictly larger than $n^2/20$. It is at most $\lfloor n^2/2\rfloor+1$ by counting ordered pairs. This proves quadratic growth, answering the subquadratic question negatively.

## 3. Adding an independent class of adjustable size

Here is a counting principle for the cyclic model, also applicable to any abelian group with the same collinearity rule. Suppose $B$ lies in a subgroup $H$, and $C$ consists of $L$ points outside $H$ with $-C-C\subseteq B$, including negative doubles. Edges inside $B$ are unchanged because all third indices there lie in $H$. No pair in $C$ is ordinary. Thus if $B$ has no ordinary triangle the union has no ordinary $K_4$.

For $x\in C$, $y\in B$, the third index $-x-y$ lies outside $H$. Nonordinary partners in $B$ are exactly $y=-x-z$ with $z\in C\setminus\{x\}$. These $L-1$ values are distinct. In particular $y=-2x$ still gives an ordinary edge. The number of edges added is $L(|B|-L+1)$. Lean proves the [lower bound needed for these edges](Ordinary/Mixed.lean).

For every $n\ge25$, let $m=\lfloor(3n+11)/23\rfloor$ and $L=n-6m$. Then $|23m-3n|\le11$ and $0\le L\le3m$. In the group of order $14m$ let $H$ be the even subgroup. Take $B$ to be all six classes $2,4,6,8,10,12$ modulo fourteen. Upon dividing by two this is exactly the six-class core of §2 without padding. It is bipartite and contributes $3m^2+6m$ edges.

Choose any $L$ indices from the classes $1,3,5$ modulo fourteen. All their negative sums belong to $B$. Thus the resulting graph is three-colourable and the ordinary line count is

$$
3m^2+6m+L(6m-L+1)
=\frac{4n^2}{23}+n-\frac{3}{23}(23m-3n)^2
\ge \frac{4n^2}{23}+n-\frac{363}{23}.
$$

The [modulo fourteen proof](Ordinary/Fourteen.lean) uses the two colours on the core and a third colour for the additional indices. The freedom to choose $L$ avoids deleting vertices from a complete residue class, an operation that could create new ordinary edges.

## 4. Nine complete classes

For $n=9m$, take the group of order $19m$ and retain all indices in the following nine classes modulo nineteen, ordered by successive multiplication by $-2$.

$$
1,\ 17,\ 4,\ 11,\ 16,\ 6,\ 7,\ 5,\ 9.
$$

Give classes at the same positions modulo three the same colour. For class $1$ paired with each of $1,11,7$, the third classes are $17,7,11$ respectively. They are present and different from both endpoint classes. Multiplication by $-2$ cycles the list and preserves equality of colours, so the graph is three-colourable.

For class $1$ the four partners $4,16,6,5$ give absent third classes $14,2,12,13$. Every vertex has at least $4m$ such partners. The $9m$ tangent edges are again distinct since $4x=x$ is impossible for the chosen classes. Their third classes are present, so the two counts are disjoint. We obtain at least

$$
\frac{9m\cdot4m}{2}+9m=\frac{2n^2}{9}+n
$$

ordinary lines. See the [finite class checks](Ordinary/Nineteen.lean) and [general count](Ordinary/Counting.lean). The argument concerns all positive multiples of nine and makes no assertion about interpolating by deletion.

See [attribution and scope](README.md#attribution-and-scope) for prior proofs, comparisons and the role of AI.
