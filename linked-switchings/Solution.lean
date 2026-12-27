module

public import LinkedSwitching

public section

/-!
# Proved solution

The definitions are in `LinkedSwitching.Defs`; the proof is in the modules of the directory
`LinkedSwitching`.
-/

open Matrix Polynomial

namespace LinkedSwitching

/-- **Main theorem.** For every `k` there are two graphs on `41 * 2 ^ k` vertices, both
controllable, with the same characteristic polynomial and the same characteristic polynomials after
deleting any vertex, that are not isomorphic. The characteristic polynomial is a product of three
distinct irreducible factors, of degrees `3 * 2 ^ k`, `3 * 2 ^ k` and `35 * 2 ^ k`, and no single
switching, for any set of factors, changes the first graph. -/
theorem exists_linked_pair (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : SimpleGraph V),
      Fintype.card V = 41 * 2 ^ k ∧
      Controllable (adj G) ∧ Controllable (adj H) ∧
      SameData (adj G) (adj H) ∧
      IsEmpty (G ≃g H) ∧
      (∃ f₁ f₂ f₃ : ℚ[X], Irreducible f₁ ∧ Irreducible f₂ ∧ Irreducible f₃ ∧
        f₁.Monic ∧ f₂.Monic ∧ f₃.Monic ∧ f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧
        f₁.natDegree = 3 * 2 ^ k ∧ f₂.natDegree = 3 * 2 ^ k ∧ f₃.natDegree = 35 * 2 ^ k ∧
        (adj G).charpoly = f₁ * f₂ * f₃) ∧
      ∀ (f : ℚ[X]) (K : SimpleGraph V), f.Monic → f ∣ (adj G).charpoly →
        SingleSwitching (adj G) f (adj K) → K = G := by
  exact exists_linked_pair_proof k

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Controllable graphs have distinct factors.** So the results below apply to every controllable graph. -/
theorem controllable_hasFactors (G : SimpleGraph V) (h : Controllable (adj G)) :
    ∃ (m : ℕ) (f : Fin m → ℚ[X]) (E : Fin m → Matrix V V ℚ), HasFactors (adj G) f E := by
  exact exists_hasFactors (adj_symm G) (h.squarefree (adj_symm G))

/-- **All graphs with the same data.** Let the characteristic polynomial of `G` have distinct irreducible factors, with
projections `E k`. The adjacency matrices of the graphs with the same data are exactly the matrices with entries `0`, `1` of the
form `∑ D k * A * E k * D k`, where the `D k` are diagonal with entries `±1` and `∑ D k * E k * D k = 1`. -/
theorem sameData_iff {ι : Type*} [Fintype ι] (G : SimpleGraph V) {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ}
    (h : HasFactors (adj G) f E) (B : Matrix V V ℚ) :
    (∃ H : SimpleGraph V, B = adj H ∧ SameData (adj G) (adj H)) ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ SignedSum (adj G) E B := by
  exact graph_iff G h B

/-- **A single switching has the same data**, for every set `S` of factors. -/
theorem singleSwitching_sameData {ι : Type*} [Fintype ι] (G H : SimpleGraph V) {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ}
    (h : HasFactors (adj G) f E) (S : Finset ι) (hs : SingleSwitching (adj G) (∏ k ∈ S, f k) (adj H)) :
    SameData (adj G) (adj H) := by
  exact single_sameData_set (adj_symm G) (adj_symm H) h S hs

/-- **Two factors** (Wang and Xu). The graphs with the same data are exactly the single switchings. -/
theorem two_factors (G H : SimpleGraph V) {f : Fin 2 → ℚ[X]} {E : Fin 2 → Matrix V V ℚ} (h : HasFactors (adj G) f E) :
    SameData (adj G) (adj H) ↔ SingleSwitching (adj G) (f 0) (adj H) := by
  exact two_iff (adj_symm G) (adj_symm H) h

/-- **Three factors.** The graphs with the same data are exactly those given by four vertex classes and vertex signs. -/
theorem three_factors (G H : SimpleGraph V) {f : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ} (h : HasFactors (adj G) f E) :
    SameData (adj G) (adj H) ↔ ∃ W d, FourClasses (adj G) E (adj H) W d := by
  exact three_iff (adj_symm G) (adj_symm H) h

/-- If at most two of the four classes occur, it is a single switching. -/
theorem singleSwitching_of_two_classes (G H : SimpleGraph V) {f : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ}
    (h : HasFactors (adj G) f E) {W : V → Option (Fin 3)} {d : V → ℚ} (hW : FourClasses (adj G) E (adj H) W d)
    (a b : Option (Fin 3)) (hab : ∀ u, W u = a ∨ W u = b) : ∃ k, SingleSwitching (adj G) (f k) (adj H) := by
  exact single_of_two_classes (adj_symm G) (adj_symm H) h hW a b hab

/-- **A sufficient condition for reconstructibility.** If the cycles do not raise the rank of the linear equations over the field
with two elements, then no other graph on the same vertices has the same data. -/
theorem reconstructible_of_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) {f : ι → ℚ[X]}
    {E : ι → Matrix V V ℚ} (h : HasFactors (adj G) f E)
    (hr : (fromRows (equations (adj G) E) (cycles E)).rank = (equations (adj G) E).rank)
    (H : SimpleGraph V) (hs : SameData (adj G) (adj H)) : H = G := by
  exact adj_inj (eq_of_rank (adj_symm G) (adj_symm H) h (adj_01 G) (adj_01 H) hr hs)

/-- **Linked switchings.** Let `u` and `s` be vectors with disjoint supports, contained in subspaces `K₁` and `K₂` that are
invariant under the adjacency matrix `A` of `G`. Let every vector of `K₁` be a multiple of `u` on the support of `u`, and every
vector of `K₂` a multiple of `s` on the support of `s`. If `Rᵀ A R` is the adjacency matrix of `H`, where `R` is the product of
the reflections in `u` and `s`, then `G` and `H` have the same data. -/
theorem sameData_of_two_reflections (G H : SimpleGraph V) {u s : V → ℝ} (hd : ∀ v, u v = 0 ∨ s v = 0)
    (K₁ K₂ : Submodule ℝ (V → ℝ)) (h1 : u ∈ K₁) (h2 : s ∈ K₂)
    (i1 : ∀ x ∈ K₁, (adj G).map ((↑) : ℚ → ℝ) *ᵥ x ∈ K₁) (i2 : ∀ x ∈ K₂, (adj G).map ((↑) : ℚ → ℝ) *ᵥ x ∈ K₂)
    (m1 : ∀ x ∈ K₁, ∃ a : ℝ, ∀ v, u v ≠ 0 → x v = a * u v) (m2 : ∀ x ∈ K₂, ∃ a : ℝ, ∀ v, s v ≠ 0 → x v = a * s v)
    (hB : (adj H).map ((↑) : ℚ → ℝ)
      = (reflection u * reflection s)ᵀ * (adj G).map ((↑) : ℚ → ℝ) * (reflection u * reflection s)) :
    SameData (adj G) (adj H) := by
  exact linked_sameData (adj_symm G) hd K₁ K₂ h1 h2 i1 i2 m1 m2 hB

end LinkedSwitching
