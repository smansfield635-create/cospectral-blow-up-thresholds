module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! The definitions of the statement. They are repeated word for word in `Challenge.lean`. -/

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

end BlowupThresholds
