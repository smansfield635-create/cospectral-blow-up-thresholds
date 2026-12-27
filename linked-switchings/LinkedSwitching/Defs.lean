module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Definitions used in the main statement
-/

namespace LinkedSwitching

open Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The adjacency matrix of `G` with rational entries. -/
noncomputable def adj (G : SimpleGraph V) : Matrix V V ℚ := by
  classical exact G.adjMatrix ℚ

/-- `A` with row and column `v` removed. For an adjacency matrix this is `G - v`. -/
def deleteVertex (A : Matrix V V ℚ) (v : V) : Matrix {i // i ≠ v} {i // i ≠ v} ℚ :=
  A.submatrix Subtype.val Subtype.val

/-- Equal characteristic polynomials, for the whole matrix and after removing any vertex. -/
def SameData (A B : Matrix V V ℚ) : Prop :=
  A.charpoly = B.charpoly ∧ ∀ v, (deleteVertex A v).charpoly = (deleteVertex B v).charpoly

/-- Controllable: the vectors `1, A 1, ..., A ^ (n - 1) 1` are linearly independent. -/
def Controllable (A : Matrix V V ℚ) : Prop :=
  LinearIndependent ℚ fun k : Fin (Fintype.card V) => (A ^ (k : ℕ)) *ᵥ (1 : V → ℚ)

/-- `E` is the orthogonal projection onto the kernel of `f(A)`. -/
def IsSpectralProjection (A : Matrix V V ℚ) (f : ℚ[X]) (E : Matrix V V ℚ) : Prop :=
  Eᵀ = E ∧ E * E = E ∧ ∀ x : V → ℚ, E *ᵥ x = x ↔ aeval A f *ᵥ x = 0

/-- `B` arises from `A` by a single switching for `f`, a factor or a product of different factors: there are two vertex classes, `W`
and its complement, with `E = 0` between them, and vertex signs `d`, such that up to these signs
`B` is `A` inside the classes and `A - 2 A E` between them. -/
def SingleSwitching (A : Matrix V V ℚ) (f : ℚ[X]) (B : Matrix V V ℚ) : Prop :=
  ∃ (E : Matrix V V ℚ) (W : V → Prop) (d : V → ℚ), IsSpectralProjection A f E ∧
    (∀ i, d i = 1 ∨ d i = -1) ∧
    (∀ i j, (W i ↔ W j) → d i * d j * B i j = A i j) ∧
    (∀ i j, ¬ (W i ↔ W j) → E i j = 0 ∧ d i * d j * B i j = (A - 2 • (A * E)) i j)

/-- The characteristic polynomial of `A` is the product of the distinct monic irreducible polynomials `f k`, and `E k` is the
orthogonal projection onto the kernel of `f k (A)`. -/
def HasFactors {ι : Type*} [Fintype ι] (A : Matrix V V ℚ) (f : ι → ℚ[X]) (E : ι → Matrix V V ℚ) : Prop :=
  (∀ k, (f k).Monic ∧ Irreducible (f k)) ∧ Function.Injective f ∧ A.charpoly = ∏ k, f k ∧
    ∀ k, IsSpectralProjection A (f k) (E k)

/-- `B = ∑ D k * A * E k * D k` for diagonal matrices `D k` with entries `±1` such that `∑ D k * E k * D k = 1`. -/
def SignedSum {ι : Type*} [Fintype ι] (A : Matrix V V ℚ) (E : ι → Matrix V V ℚ) (B : Matrix V V ℚ) : Prop :=
  ∃ D : ι → V → ℚ, (∀ k i, D k i = 1 ∨ D k i = -1) ∧
    1 = ∑ k, diagonal (D k) * E k * diagonal (D k) ∧
    B = ∑ k, diagonal (D k) * (A * E k) * diagonal (D k)

/-- The description for three factors: the vertices are divided into four classes `none`, `some 0`, `some 1`, `some 2`, and
`d` are vertex signs. Up to these signs, `B` is `A` inside the classes, `A - 2 A E k` between `none` and `some k`, and
`-(A - 2 A E k)` between the two classes other than `none` and `some k`; and `E k = 0` between the classes in question. -/
def FourClasses (A : Matrix V V ℚ) (E : Fin 3 → Matrix V V ℚ) (B : Matrix V V ℚ) (W : V → Option (Fin 3)) (d : V → ℚ) :
    Prop :=
  (∀ u, d u = 1 ∨ d u = -1) ∧
  (∀ u v, W u = W v → d u * d v * B u v = A u v) ∧
  (∀ u v k, W u = none → W v = some k → E k u v = 0 ∧ d u * d v * B u v = (A - 2 • (A * E k)) u v) ∧
  ∀ u v i j k, i ≠ j → k ≠ i → k ≠ j → W u = some i → W v = some j →
    E k u v = 0 ∧ d u * d v * B u v = -((A - 2 • (A * E k)) u v)

section certificate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix V V ℚ) (E : ι → Matrix V V ℚ)

open Classical in
/-- The factors `k` with `E k i i ≠ 0` and `E k j j ≠ 0`. -/
noncomputable def common (i j : V) : Finset ι := Finset.univ.filter fun k => E k i i ≠ 0 ∧ E k j j ≠ 0

/-- Signs `p k` that satisfy the two conditions at the pair `i, j` which a graph with the same data must satisfy. -/
def Allowed (i j : V) (p : ι → ℚ) : Prop :=
  (∀ k, p k = 1 ∨ p k = -1) ∧ ∑ k ∈ common E i j, p k * E k i j = 0 ∧
    (∑ k ∈ common E i j, p k * (A * E k) i j = 0 ∨ ∑ k ∈ common E i j, p k * (A * E k) i j = 1)

/-- The pair `i, j` has a common factor, and all allowed signs are constant on the common factors. -/
def Rigid (i j : V) : Prop :=
  i ≠ j ∧ (common E i j).Nonempty ∧ ∀ p, Allowed A E i j p → ∀ k ∈ common E i j, ∀ l ∈ common E i j, p k = p l

/-- The unknowns: pairs of a vertex `i` and a factor `k` with `E k i i ≠ 0`. They are the edges of a bipartite graph. -/
abbrev Unknown := {x : V × ι // E x.2 x.1 x.1 ≠ 0}

open Classical in
/-- The linear equations over the field with two elements. For a rigid pair `i, j` and common factors `k, l`:
`s (i,k) + s (j,k) + s (i,l) + s (j,l) = 0`, and `s (i,k) + s (j,k) = 0` if the constant signs `-1` are not allowed. -/
noncomputable def equations : Matrix ((V × V × ι × ι) ⊕ (V × V × ι)) (Unknown E) (ZMod 2)
  | .inl (i, j, k, l), x => if Rigid A E i j ∧ k ∈ common E i j ∧ l ∈ common E i j then
      (if x.1 = (i, k) then 1 else 0) + (if x.1 = (j, k) then 1 else 0) +
        (if x.1 = (i, l) then 1 else 0) + (if x.1 = (j, l) then 1 else 0) else 0
  | .inr (i, j, k), x => if Rigid A E i j ∧ k ∈ common E i j ∧ ¬ Allowed A E i j (fun _ => -1) then
      (if x.1 = (i, k) then 1 else 0) + (if x.1 = (j, k) then 1 else 0) else 0

open Classical in
/-- The cycle space of the bipartite graph: sets of edges that contain an even number of edges at every vertex and at
every factor. -/
def IsCycle (c : Unknown E → ZMod 2) : Prop :=
  (∀ i, ∑ x, (if x.1.1 = i then c x else 0) = 0) ∧ ∀ k, ∑ x, (if x.1.2 = k then c x else 0) = 0

/-- The matrix whose rows are the elements of the cycle space. Its row space is the same as for a basis. -/
def cycles : Matrix {c : Unknown E → ZMod 2 // IsCycle E c} (Unknown E) (ZMod 2) := fun c x => c.1 x

end certificate

/-- The reflection that maps `u` to `-u`. -/
noncomputable def reflection (u : V → ℝ) : Matrix V V ℝ := 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

end LinkedSwitching
