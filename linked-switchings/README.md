# Linked switchings and the spectral reconstruction of controllable graphs

A Lean 4 formalization (Lean 4.37.1, Mathlib v4.37.1).

## The result

Two graphs on the same vertices have the *same data* if their adjacency matrices have the same characteristic polynomial, and still
have the same characteristic polynomial after any one vertex is deleted from both. A graph with adjacency matrix `A` on `n` vertices is
*controllable* if the vectors `1, A 1, ..., A^(n-1) 1` are linearly independent, where `1` is the all-ones vector. Which controllable
graphs are determined up to isomorphism by these data is an open question of Lv, Wang, Wang and Zhang. This repository does not answer it.

One way to obtain a graph with the same data is a *single switching*: the vertices are divided into two classes, and the adjacency
matrix is changed only between the classes, by means of a set of irreducible factors of the characteristic polynomial. When there are exactly
two irreducible factors, every graph with the same data arises in this way (Wang and Xu).

**Main theorem** (`exists_linked_pair`). For every `k` there are two graphs `G` and `H` on the same `41 * 2^k` vertices such that

1. both are controllable;
2. they have the same data;
3. they are not isomorphic;
4. the characteristic polynomial of `G` is a product of three distinct monic irreducible polynomials over the rationals, of degrees
   `3 * 2^k`, `3 * 2^k` and `35 * 2^k`;
5. every single switching of `G`, for any set of irreducible factors of its characteristic polynomial, gives `G` itself.

So with three factors single switchings do not explain all pairs of graphs with the same data.

**All results in `Challenge.lean`:**

| Theorem | Statement |
|---|---|
| `exists_linked_pair` | The main theorem above. |
| `controllable_hasFactors` | The characteristic polynomial of a controllable graph is a product of distinct irreducible factors, with an orthogonal projection `E_k` for each. So the next results apply to every controllable graph. |
| `sameData_iff` | For any number of distinct factors, the adjacency matrices of the graphs with the same data are exactly the matrices `B` with entries 0 and 1 of the form `B = sum D_k A E_k D_k`, where the `D_k` are diagonal with entries `1` or `-1` and `sum D_k E_k D_k = I`. |
| `singleSwitching_sameData` | A single switching, for any set of factors, has the same data. |
| `two_factors` | For two factors the graphs with the same data are exactly the single switchings (Wang and Xu). |
| `three_factors` | For three factors they are exactly the graphs given by a division of the vertices into four classes, with explicit conditions between the classes. |
| `singleSwitching_of_two_classes` | If at most two of the four classes occur, it is a single switching. |
| `reconstructible_of_rank` | A sufficient condition for a graph to be determined by its data, for any number of factors, by comparing two ranks over the field with two elements. |
| `sameData_of_two_reflections` | A general form of linked switchings: two reflections in vectors with disjoint supports, under a condition on invariant subspaces. |

## What is formalized and what is not

**Formalized:** the nine theorems above, with every step of their proofs, including all computations for the first graph. They contain all theorems of the
manuscript that this repository accompanies. No axioms are used beyond `propext`, `Classical.choice` and `Quot.sound`, and the proof contains no `sorry`.

**Not formalized:** the programs in `supplement/` and all counts obtained with them, on which nothing in the formal proof depends; in particular the statements
about all controllable graphs with at most ten vertices. Also not formalized are the remarks in the last section of the manuscript.

**Limits of the claim.** The main theorem rules out single switchings in the sense of the definition `SingleSwitching`, not every conceivable
switching operation. It states that such pairs exist and gives no information on how common they are. It does not name the graphs; the
proof uses an explicit graph with 41 vertices.

### Comparison with the theorems on paper

| On paper | In Lean |
|---|---|
| same data | `SameData`: equal characteristic polynomials over the rationals, for the whole matrix and after deleting any vertex |
| controllable | `Controllable`: linear independence of `1, A 1, ..., A^(n-1) 1` over the rationals |
| orthogonal projection onto the kernel of `f(A)` | `IsSpectralProjection`: symmetric, idempotent, with the kernel as its set of fixed vectors |
| single switching | `SingleSwitching`: two classes, the projection is zero between them, and up to vertex signs the new matrix is `A` inside the classes and `A - 2AE` between them |
| distinct irreducible factors with their projections | `HasFactors`: the characteristic polynomial is the product of distinct monic irreducible polynomials `f k`, and `E k` is the projection for `f k` |
| the form of `B` in `sameData_iff` | `SignedSum` |
| the four classes `W_0, ..., W_3` | `FourClasses`: a map to `none`, `some 0`, `some 1`, `some 2` |
| rigid pairs, the equations `M`, the cycle matrix `C` | `Rigid`, `equations`, `cycles`. On paper the rows of `C` are a basis of the cycle space, in Lean all its elements; the rank is the same. Redundant equations are listed |
| `K_1`, `K_2` in the general linked switching | real subspaces. Two assumptions on paper are not needed in Lean: that `K_1` and `K_2` are orthogonal, and that `u` and `s` have constant absolute value on their supports |

A *set* of factors is given in Lean by the product of the factors in it. As the factors are distinct and irreducible, the monic divisors of
the characteristic polynomial are exactly these products. The formal proof reduces a set to its complement: this replaces `E` by `I - E` and
changes `A - 2AE` only by a sign, which the vertex signs absorb.

## How the formal proof goes

The first graph has 41 vertices. The second is `R^T A R`, where `R` is a product of two reflections that belong to two different factors.
Neither reflection alone gives a graph. The next pair is obtained by attaching a leaf to every vertex of both graphs.

| Module | Content |
|---|---|
| `Data` | The tables of integers for the first graph, generated by a program. Nothing about them is assumed. |
| `ListCalc`, `Seed`, `SeedSplit` | Calculations with the tables, carried out by Lean's kernel, and the passage from tables to matrices. |
| `Twist`, `SeedPoly` | Attaching leaves replaces a factor `f` of degree `d` by `x^d f(x - 1/x)`. The three factors of the first graph are irreducible modulo 19, 11 and 3, and stay irreducible under this substitution. |
| `Cyclic` | Controllability, from the space spanned by `1, A 1, A^2 1, ...`. |
| `Mate` | The second graph: equal diagonal entries of all powers give equal data. The graphs are not isomorphic because `R` is not a permutation matrix. |
| `Split` | The property carried from each pair to the next, and why it leaves no room for a single switching. |
| `Corona` | Attaching a leaf to every vertex preserves that property. |
| `Main`, `Defs` | The induction, the main theorem, and the definitions of `Challenge.lean`. |
| `Criterion` | `sameData_iff`. The entries of `h(A)` are read off from the adjugate of `x - A` modulo the characteristic polynomial. Modulo one factor, the adjugates of two graphs with the same data have rank one and equal diagonals, so they agree up to signs. |
| `Sets` | Sets of factors, and the reduction of a set to its complement. |
| `Classes`, `Certificate`, `Linked`, `Graphs` | Two and three factors; the rank condition; two reflections; the statements for graphs. |

## Relation to earlier work

Tutte proved that a graph with irreducible characteristic polynomial is determined by its data. Wang and Xu (2007, 2009) treated two
irreducible factors. Lv, Wang, Wang and Zhang (2026) ask which controllable graphs are determined. Farrugia (2019) showed how an orthogonal
similarity between two graphs extends to larger graphs. Attaching leaves was used by Yu, Liu, Zhang and Heng (2021) to construct graphs with
irreducible characteristic polynomial. Substitutions of the kind used in `Twist` are classical over finite fields (Cohen, Meyn).

The argument on signs behind `sameData_iff` is due to Wang and Xu (2007) for two factors, and `two_factors` is their result.

We found no earlier example of a graph with the same data that is not explained by single switchings, and no earlier version of `three_factors` and `reconstructible_of_rank`. The search was not exhaustive, and it has not been established that the result is new. The
2009 paper of Wang and Xu and the 2026 paper of Lv, Wang, Wang and Zhang were available to us only in part. We know of no earlier
formalization. References are in `formalization.yaml`.

## Who did what

This work grew out of a research project that Sean Mansfield began in late December 2025 on how systems keep their stability, build up
internal stress and fail. The author originated and directed that project, developed its questions, decided what to pursue and coordinated
the checking of each AI system's work by the other. The mathematics, the Lean code, the programs, the literature search and this text were
produced by AI systems, Claude (Anthropic) and ChatGPT (OpenAI). The author is not a mathematician, did not write the mathematics or the Lean
code and has not personally checked the proof. For this reason the project relied on formal proof and on the two systems checking each
other. Responsibility for this project rests with the author.

Claude found the first linked pair (27 vertices, not controllable), the descriptions of all graphs with the same data, the general form of linked switchings and a first form of the rank
condition, and wrote all Lean code. ChatGPT found the first controllable pair and the infinite family with its proof on paper, gave the rank condition its present form, and corrected a sign in the description for three
factors. Each system checked the written arguments of the other. Claude compared the formal statements with the theorems on paper. ChatGPT
compared them separately, first an earlier version and then the additions that resulted, without running the proof checkers. No human mathematician has reviewed the work.

## Checking it

In the folder `linked-switchings`:

    lake exe cache get
    lake build
    scripts/verify-comparator.sh

The last command compares `Solution.lean` with `Challenge.lean` and replays the proof through Lean's kernel and two independent
kernels. It needs Linux with `bwrap`. `scripts/check-lean-sources.py` and `scripts/validate-formalization.rb` check the file format and the metadata.

## Licence

Apache-2.0, see `LICENSE` in the root of the repository.
