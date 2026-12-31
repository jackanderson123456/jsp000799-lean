# Ordinary lines without an ordinary clique

[Erdős 960](https://www.erdosproblems.com/960) · [JSP-000799](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000799) · Lean 4.34.1

An ordinary line meets a finite point set in exactly two points. How many such lines force a set of $r$ points whose joining lines are all ordinary in the original configuration?

**For every $n\ge25$ we construct $n$ points with no four collinear and no ordinary four-clique, determining at least $4n^2/23+n-363/23$ ordinary lines.** The construction adds a variable number of points to a six-class bipartite example. When $9\mid n$ a different construction gives $2n^2/9+n$ ordinary lines. Both results, and the full quadratic-order answer for $r\ge3$, are proved in Lean.

- [Mathematical proof of the formalized results](PROOF.md)
- [Definitions and threshold theorems](Ordinary.lean)
- [Separate mathematical supplement](SUPPLEMENT.md) giving $13n^2/68+n-69$ for $n\ge31$ using a two-component cubic. This stronger uniform bound is **outside the Lean verification**.

## Statements

In [the original problem, pp. 101–102](https://static.renyi.hu/~p_erdos/1984-18.pdf#page=2), at most $d$ collinear corresponds to forbidding $k=d+1$ collinear. Let $f(n,r,k)$ be the least nonnegative integer $t$ for which at least $t$ ordinary lines force an ordinary clique on at least $r$ points, among $n$-point sets with no $k$ collinear. In the feasible range of [APSSV, §2.1](https://arxiv.org/pdf/2604.06609#page=2), this is $F_{r,k}(n)+1$. A larger clique contains an $r$-point one. In the absence of any feasible counterexample the threshold is zero.

| Theorem in namespace Ordinary | Hypotheses | Conclusion |
| --- | --- | --- |
| [minimum](Ordinary.lean) | All parameters | The threshold forces a clique and is minimal |
| [erdos960](Ordinary.lean) | $r\ge3$, $k\ge4$, $n\ge72$ | $n^2 < 20 f(n,r,k)$ and $f(n,r,k)\le\lfloor n^2/2\rfloor+1$ |
| [improved](Ordinary.lean) | $r,k\ge4$, $n\ge25$ | $4n^2+23n+23\le23f(n,r,k)+363$ |
| [multiples](Ordinary.lean) | $r,k\ge4$, $n>0$, $9\mid n$ | $2n^2+9n+9\le9f(n,r,k)$ |

This is the nontrivial range of the subquadratic question. For comparison, a single ordinary line already provides a pair, and for $n\ge r$ with no three collinear every pair is ordinary. The main theorems make no assertion of an optimal coefficient or exact threshold.

[Bounds.lean](Ordinary/Bounds.lean) gives the actual point sets by existence theorems named **triangle_free**, **four_free** and **nine_dvd**. The first works for $n\ge30$ and gives at least $(n^2-28n)/12$ lines. [Plane.lean](Ordinary/Plane.lean) counts both orientations of each ordinary pair and divides by two. This counts each ordinary line exactly once because its two points in the full configuration determine it uniquely. The determinant definition is in [Curve.lean](Ordinary/Curve.lean).

## Reproduce

Use a fresh checkout of the desired commit with Git and Elan. The [toolchain](lean-toolchain) selects Lean 4.34.1. The [manifest](lake-manifest.json) pins mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612 and all eight transitive packages. From the repository root run

~~~sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --verbose Ordinary Audit
lake env leanchecker --fresh --verbose Audit
~~~

The cache command fetches the pinned mathlib build artifacts. The first checker command replays project modules against their imports. The last command includes the transitive imports and can take considerably longer. [Audit.lean](Audit.lean) queries fifteen declarations, including all four threshold results and all three plane bounds. Expected axiom dependencies for each are **propext**, **Classical.choice** and **Quot.sound**. The class computations use kernel reduction. The statements and proofs are in the same declarations.

## Attribution and scope

- [Alexeev, Putterman, Sawhney, Sellke and Valiant, Theorem 2.1](https://arxiv.org/pdf/2604.06609#page=3) settled the quadratic-order question. Their lower bound is $n^2/12-10n/3$. The six-class core here is theirs. [Their introductory discussion](https://arxiv.org/html/2604.06609v1#S1) also links a [public ChatGPT solution](https://chatgpt.com/share/69d2896e-20f4-8333-89a1-f9b86eb7f95f) giving $n^2/8-O(n)$ for $r\ge4$ using a partial odd coset.
- [Daniel Seijo's project](https://github.com/palmentropyc/erdos-960/tree/4bdc13edde97ed24f1b3f1d46151c5f35f1089e2), which credits Claude for its proofs, reports $n^2/4-n/2$ for $r=4$ when $36\mid n$. This is asymptotically stronger on that progression. Its Corollary 2(b) also gives stronger leading constants for $r\ge5$. Its Theorem 3 provides the triangle-free core for our mathematical supplement.
- Earlier formalizations include [plby](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos960.lean), [CollinYuanjieRen](https://github.com/CollinYuanjieRen/awards/blob/1689dfedc56aa2ccaf217cc08510c3528e33c710/submissions/jsp-000799-cyr/Jsp799/Main.lean), [beaaan](https://github.com/beaaan/jsp-lean-proofs/blob/aa3f76fa46a1d7a352bed3533066ccb350b4834e/JSPProofs/JSP000799.lean) and [noahbenjamin1994](https://github.com/noahbenjamin1994/erdos-960-lean/blob/9b4c702a4a5fe33082e5ee2e7b8d4f0a92467d2b/README.md#L93-L115). The last already uses a trigonometric realization. Up to reversing the parameter, our coordinates are an affine transform of that model by the triple-angle identity. This project makes no claim to the first solution, first formalization or first parametrization.
- The contribution for review is the quantitative extension for $r=4$, especially coverage of **every sufficiently large size**, plus the modulo nineteen progression and the accompanying Lean proofs. The partial class idea is combined with a core that already has quadratically many ordinary edges. The proofs in this repository were written for this project. Priority and mathematical acceptance remain subject to review.
- [jackanderson123456](https://github.com/jackanderson123456) directed the project and authorized submission. OpenAI Codex and its collaborating agents developed the extensions, wrote the mathematical proofs and Lean implementation, and ran the checks. These are AI-assisted results. There is no claim of independent human verification, award eligibility or award approval.
