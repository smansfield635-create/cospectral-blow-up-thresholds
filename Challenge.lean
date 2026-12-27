module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Cospectral networks with very different blow-up thresholds

A disturbance starts at one vertex `v` of a finite weighted graph. It spreads by diffusion, is damped, and is
amplified at every vertex by a quadratic reaction:

  `u' = -L u - c u + u²`,  `u(0) = a e_v`,

where `L` is the graph Laplacian and `c > 0`. Small disturbances die out and large ones blow up in finite time.

The spectrum of `L`, together with the spectrum of `L` with the row and column of `v` deleted, determines the
linear response `(e^(-tL))_vv` at `v`. The theorems below say that these two spectra do not determine the
critical size, at which blow-up begins, not even up to a constant factor. The main theorem is
`exists_criticalSize_gt`. The other five are the facts that its statement rests on: that solutions are unique, what blow-up means, that the
critical size exists and is unique, that the two spectra determine the linear response, and a form of the
separation that does not mention critical sizes.

The graphs have real edge weights; nothing is claimed about unweighted graphs.
-/

open Matrix Filter Topology

namespace BlowupThresholds

/-- `w` is a finite connected weighted graph without loops: the weights are symmetric and nonnegative,
and any two vertices are joined by a path of edges of positive weight. -/
structure IsGraph {V : Type} (w : V → V → ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  nonneg : ∀ x y, 0 ≤ w x y
  loopless : ∀ x, w x x = 0
  connected : ∀ x y, Relation.ReflTransGen (fun x y => 0 < w x y) x y

/-- The Laplacian matrix `L` of the weights `w`: weighted degrees on the diagonal, minus the weights. -/
def laplacian {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun x => ∑ y, w x y) - Matrix.of w

/-- The Laplacian matrix with the row and the column of the vertex `v` deleted. -/
def deletedLaplacian {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (v : V) :
    Matrix {x // x ≠ v} {x // x ≠ v} ℝ := (laplacian w).submatrix Subtype.val Subtype.val

/-- The linear response at `v`: the diagonal entry `(e^(-tL))_vv` of the matrix exponential. -/
noncomputable def linearResponse {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (v : V) (t : ℝ) : ℝ :=
  NormedSpace.exp ((-t) • laplacian w) v v

/-- `u` solves `u' = -L u - c u + u²` on `[0, T]`: every coordinate is continuous on `[0, T]` and satisfies
the equation on `(0, T)`. Here `(L u)_x = ∑ y, w x y * (u_x - u_y)`, and the square is taken at each vertex. -/
def IsSolution {V : Type} [Fintype V] (w : V → V → ℝ) (c T : ℝ) (u : ℝ → V → ℝ) : Prop :=
  ∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun t => u t x) (∑ y, w x y * (u t y - u t x) - c * u t x + u t x ^ 2) t

/-- A disturbance of size `a` at `v` dies out: some solution with `u(0) = a e_v` exists for all times
and tends to `0` at every vertex. -/
def DiesOut {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (c : ℝ) (v : V) (a : ℝ) : Prop :=
  ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ (∀ T, IsSolution w c T u) ∧
    ∀ x, Tendsto (fun t => u t x) atTop (𝓝 0)

/-- A disturbance of size `a` at `v` blows up: for some finite time `T > 0` there is no solution on
`[0, T]` with `u(0) = a e_v`. By `blowsUp_iff` this means that a coordinate tends to infinity in finite time. -/
def BlowsUp {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (c : ℝ) (v : V) (a : ℝ) : Prop :=
  ∃ T > 0, ¬ ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ IsSolution w c T u

/-- `θ` is the critical size at `v`: disturbances smaller than `θ` die out and larger ones blow up.
Nothing is said about size exactly `θ`. By `existsUnique_criticalSize` there is exactly one such number for
every connected weighted graph, every vertex and every `c > 0`. -/
def IsCriticalSize {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (c : ℝ) (v : V) (θ : ℝ) :
    Prop :=
  0 ≤ θ ∧ (∀ a, 0 ≤ a → a < θ → DiesOut w c v a) ∧ ∀ a, θ < a → BlowsUp w c v a

/-- **Solutions are unique.** Two solutions on `[0, T]` with the same initial values agree on `[0, T]`. So `DiesOut`
and `BlowsUp` are statements about the solution. -/
theorem isSolution_unique {V : Type} [Fintype V] {w : V → V → ℝ} (hw : IsGraph w) {c : ℝ} (hc : 0 < c)
    {T : ℝ} {u u' : ℝ → V → ℝ} (hu : IsSolution w c T u) (hu' : IsSolution w c T u') (h0 : u 0 = u' 0) :
    ∀ t ∈ Set.Icc 0 T, u t = u' t := by
  sorry

/-- **Blow-up means growth to infinity.** For initial size `a ≥ 0`, there is no solution up to some finite time exactly
if there are a finite time `T > 0` and a solution on `[0, T)` with a coordinate that tends to infinity at `T`. -/
theorem blowsUp_iff {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} (hw : IsGraph w) {c : ℝ}
    (hc : 0 < c) (v : V) {a : ℝ} (ha : 0 ≤ a) :
    BlowsUp w c v a ↔ ∃ T > 0, ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ (∀ S < T, IsSolution w c S u) ∧
      ∃ x, Tendsto (fun t => u t x) (𝓝[<] T) atTop := by
  sorry

/-- **The critical size exists.** For every connected weighted graph, every vertex `v` and every `c > 0` there is
exactly one critical size `θ`, and it lies between `c` and `c` plus the weighted degree of `v`. -/
theorem existsUnique_criticalSize {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} (hw : IsGraph w)
    {c : ℝ} (hc : 0 < c) (v : V) :
    ∃ θ, IsCriticalSize w c v θ ∧ c ≤ θ ∧ θ ≤ c + ∑ y, w v y ∧ ∀ θ', IsCriticalSize w c v θ' → θ' = θ := by
  sorry

/-- **The two spectra determine the linear response.** Equality of spectra is stated as equality of
characteristic polynomials. -/
theorem linearResponse_eq {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {wX : X → X → ℝ} {wY : Y → Y → ℝ} {v : X} {w : Y}
    (h1 : (laplacian wX).charpoly = (laplacian wY).charpoly)
    (h2 : (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly) (t : ℝ) :
    linearResponse wX v t = linearResponse wY w t := by
  sorry

/-- **Separation of sizes.** For every damping `c > 0` and every `B` there are two connected weighted graphs
of equal order, with the same Laplacian spectrum and the same spectrum after the row and column of the
starting vertex are deleted, and numbers `a` and `b > 0` with `a > B b`, such that on the first graph every
disturbance of size at most `a` dies out, and on the second graph every disturbance of size at least `b`
blows up. Equality of spectra is stated as equality of characteristic polynomials. -/
theorem exists_separated_pair {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (v : X) (w : Y)
    (a b : ℝ), IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (laplacian wX).charpoly = (laplacian wY).charpoly ∧
    (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly ∧
    0 < b ∧ B * b < a ∧
    (∀ a', 0 ≤ a' → a' ≤ a → DiesOut wX c v a') ∧ ∀ b', b ≤ b' → BlowsUp wY c w b' := by
  sorry

/-- **Main theorem.** For every damping `c > 0` and every `B` there are two finite connected weighted graphs of
equal order, with vertices `v` and `w`, such that
(i) the Laplacians have the same spectrum;
(ii) they have the same spectrum after the row and column of `v`, respectively `w`, are deleted, and `v` and `w`
have the same linear response;
(iii) the critical sizes `θX` at `v` and `θY` at `w` exist and satisfy `θX > B θY`. -/
theorem exists_criticalSize_gt {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (v : X) (w : Y),
    IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (laplacian wX).charpoly = (laplacian wY).charpoly ∧
    (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly ∧
    (∀ t, linearResponse wX v t = linearResponse wY w t) ∧
    ∃ θX θY, IsCriticalSize wX c v θX ∧ IsCriticalSize wY c w θY ∧ B * θY < θX := by
  sorry

end BlowupThresholds
