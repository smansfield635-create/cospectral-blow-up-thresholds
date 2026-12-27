# Cospectral networks with very different blow-up thresholds

A Lean 4 formalization (Lean 4.37.1, Mathlib v4.37.1).

## The result

Let `G` be a finite connected graph with nonnegative symmetric real edge weights `w`, let `L` be its Laplacian and let
`c > 0`. A disturbance of size `a` starts at one vertex `v`, spreads by diffusion, is damped, and is amplified at every
vertex by a quadratic reaction:

    u' = -L u - c u + u^2,     u(0) = a e_v.

Small disturbances die out and large ones blow up in finite time. The *critical size* `θ` at `v` separates the two cases.

The linear equation `u' = -L u - c u` describes small disturbances to first order. What it shows at `v` is the *linear response*
`(e^(-tL))_vv`. It is determined by the spectrum of `L` and the spectrum of `L` with the row and column of `v` deleted.
The question is how much these two spectra say about the critical size.

**Main theorem** (`exists_criticalSize_gt`). For every `c > 0` and every `B` there are two finite connected weighted graphs of equal
order, with vertices `v` and `w`, such that

1. the Laplacians have the same spectrum;
2. they have the same spectrum after the row and column of `v`, respectively `w`, are deleted, and `v` and `w` have the same
   linear response;
3. the critical sizes `θX` at `v` and `θY` at `w` exist and satisfy `θX > B θY`.

So the two spectra do not determine the critical size, not even up to a constant factor.

The other theorems in `Challenge.lean` are the facts that this statement rests on.

| Theorem | Statement |
|---|---|
| `isSolution_unique` | Two solutions with the same initial values agree. |
| `blowsUp_iff` | For `a >= 0`, there is no solution up to some finite time exactly if there is a solution on some `[0, T)` with a coordinate that tends to infinity at `T`. |
| `existsUnique_criticalSize` | For every connected weighted graph, every vertex `v` and every `c > 0` there is exactly one critical size, and it lies between `c` and `c + d_v`, where `d_v` is the weighted degree. |
| `linearResponse_eq` | If two graphs agree in both spectra, the linear responses at the two vertices are equal at all times. |
| `exists_separated_pair` | The separation without critical sizes: numbers `a` and `b > 0` with `a > B b`, such that every size in `[0, a]` on the first graph dies out and every size of at least `b` on the second blows up. |

Conventions. Equality of spectra is equality of characteristic polynomials. *Dies out* means that a solution exists for all
times and tends to `0` at every vertex. *Blows up* means that for some finite `T > 0` there is no solution on `[0, T]`.
A solution on `[0, T]` is continuous on `[0, T]` and satisfies the equation on `(0, T)`.

## What is formalized and what is not

**Formalized:** all six theorems, with every step of their proofs. No axioms are used beyond `propext`, `Classical.choice` and
`Quot.sound`, and the proof contains no `sorry`. The main theorem has no hypothesis besides `c > 0`.

**Not formalized:** the numerical programs in `supplement/`, on which nothing in the formal proof depends, and the further results of
the unpublished manuscript that this repository accompanies (bounds for the critical size in terms of the linear response, and
their corollaries). They are not claimed here.

**Limits of the claim.** The theorems state that such pairs exist. They do not say that such pairs are common. The graphs in the proof can be
very large and have weights of very different sizes. Nothing is claimed about unweighted graphs. The equation is a simple model of
amplification, and nothing here is a statement about the safety of a real system.

### Comparison with the theorem on paper

The main theorem is Theorem 3 of the manuscript. How the words of that theorem are rendered:

| On paper | In Lean |
|---|---|
| finite connected weighted graph | `IsGraph`: symmetric nonnegative weights, no loops, any two vertices joined by a path of positive weights |
| same spectrum | equal characteristic polynomials over the reals, hence equal eigenvalues with multiplicities |
| linear response `K(t) = (e^(-tL))_vv` | `linearResponse`, with the matrix exponential of Mathlib |
| the solution tends to `0` | `DiesOut`, with `isSolution_unique` |
| the solution blows up in finite time | `BlowsUp`, with `blowsUp_iff` |
| critical size `θ_v` | `IsCriticalSize`, with `existsUnique_criticalSize` |

As on paper, nothing is said about the initial size exactly `θ_v`.

## How the formal proof goes

Both graphs have a root, where the disturbance starts, a reservoir of `m` vertices joined to the root by edges of weight 1, and `l`
further groups of vertices, the slow stages. In the *star* `X` each stage is joined directly to the root. In the *chain* `Y` each stage is joined
to the one before it and is much slower. The proof is for `c = 1`; the general case follows by scaling time, size and weights.

| Module | Content |
|---|---|
| `Cascade` | Scalar inequalities. If `z' >= z^2 - λ z` and `z` starts above `λ`, then `z` cannot exist for all times. A stage of normalized size `b < 1` passes nearly `-log(1 - b) > b + b^2/2` on to a much slower next stage. So from any `b > 0` finitely many stages lead above 1. |
| `Chain` | The choice of the constants for all stages at once, and the conclusion that the chain has no solution up to some time. |
| `Cauer` | Rational data for star and chain with the same response and stages as well separated as desired. By induction: one very slow vertex is added to the star, and the chain for the new response is obtained by a limit argument. This is the classical equivalence of Foster and Cauer networks. |
| `Flow` | The network equation: comparison, nonnegativity, and existence for all times below a supersolution. |
| `Critical` | The critical size exists: solutions are unique, ordered and, if they exist for all times, bounded; if a solution of size `a1` does not die out, then `f(t)` times it, with a factor `f` that grows linearly without bound, stays below every solution of larger size, which therefore cannot exist for all times. Also: a solution that cannot be continued has a coordinate that tends to infinity. |
| `Response` | The two spectra determine the diagonal entry at the vertex of every power of `L`, and so of `e^(-tL)`. |
| `Net` | Passage between a graph and its groups of vertices. The averages over the groups satisfy the differential inequality, by convexity of the square. |
| `Dets`, `Hub`, `Model` | The spectra. Edges are added between vertices of the same group so that all group totals agree. They do not change solutions that are constant on groups. The characteristic polynomials with and without the root are computed from the group matrices. |
| `Star` | The star stays bounded and tends to zero, by an explicit supersolution. |
| `Blow` | The chain blows up. |
| `Main` | The choice of the constants, the theorem for `c = 1`, and the scaling. |
| `Defs`, `Statement` | The definitions of `Challenge.lean`, and the passage from the internal statements to the public ones. |

## Relation to earlier work

The equivalence of star and chain is classical (Foster and Cauer networks; see Storer 1957). That cospectral networks can behave differently under
nonlinear dynamics is not new: Niu, Shu and Zhao (arXiv:2608.20704) prove that a bistable system reaches opposite consensus states on
two cospectral graphs, from initial data spread over all vertices. Blow-up on graphs is studied by Lin and Wu, by Chung and Choi, by Grillo,
Meglioli and Punzo, and by Punzo and Zucchero; these papers give conditions for blow-up or global existence on a given graph.

We found no earlier result that compares blow-up thresholds of networks with equal linear response. The search was not exhaustive, and it
has not been established that the result is new. We know of no earlier formalization. References are in `formalization.yaml`.

## Who did what

This work grew out of a research project that Sean Mansfield began in late December 2025 on how systems keep their stability, build up
internal stress and fail. The author originated and directed that project, developed its questions, decided what to pursue and coordinated
the checking of each AI system's work by the other. The starting question, whether things that look alike
can differ in how much they withstand before they run away, is the author's. Its mathematical form, the proofs, the Lean code, the
programs, the literature search and this text were produced with AI systems, Claude (Anthropic) and ChatGPT (OpenAI). The author is not a mathematician,
did not write the mathematics or the Lean code and has not personally checked the proof. For this reason the project relied on formal
proof and on the two systems checking each other. Responsibility for this repository rests with the author.

Claude proposed the pair of star and chain and wrote all Lean code. ChatGPT proposed the chain of slower and slower stages and the
completion to cospectral graphs. Each system checked the written arguments of the other. ChatGPT compared an earlier formal
statement, now `exists_separated_pair`, with the theorem on paper, but did not run the files. It has not seen the other five formal statements. No
human mathematician has reviewed the work.

## Checking it

    lake exe cache get
    lake build
    scripts/verify-comparator.sh

The last command compares `Solution.lean` with `Challenge.lean` and replays the proof through Lean's kernel and two independent
kernels. It needs Linux with `bwrap`. `scripts/check-lean-sources.py` and `scripts/validate-formalization.rb` check the file format and the metadata.

## Licence

Apache-2.0, see `LICENSE`.
