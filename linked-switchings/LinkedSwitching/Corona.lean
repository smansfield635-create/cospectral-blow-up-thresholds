module

public import LinkedSwitching.Mate
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Attaching a leaf to every vertex -/

namespace LinkedSwitching

open Matrix Polynomial

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The adjacency matrix after attaching one new leaf to every vertex. -/
def corona (A : Matrix V V ℚ) : Matrix (V ⊕ V) (V ⊕ V) ℚ := fromBlocks A 1 1 0

/-- Two copies of `M` along the diagonal. -/
def dbl (M : Matrix V V ℚ) : Matrix (V ⊕ V) (V ⊕ V) ℚ := fromBlocks M 0 0 M

theorem dbl_mul (M N : Matrix V V ℚ) : dbl M * dbl N = dbl (M * N) := by
  simp [dbl, fromBlocks_multiply]

theorem dbl_add (M N : Matrix V V ℚ) : dbl (M + N) = dbl M + dbl N := by
  simp [dbl, fromBlocks_add]

theorem dbl_one : dbl (1 : Matrix V V ℚ) = 1 := fromBlocks_one

theorem dbl_zero : dbl (0 : Matrix V V ℚ) = 0 := by simp [dbl]

theorem dbl_transpose (M : Matrix V V ℚ) : (dbl M)ᵀ = dbl Mᵀ := by
  simp [dbl, fromBlocks_transpose]

theorem dbl_smul (c : ℚ) (M : Matrix V V ℚ) : dbl (c • M) = c • dbl M := by
  simp [dbl, fromBlocks_smul]

theorem dbl_pow (M : Matrix V V ℚ) (k : ℕ) : dbl M ^ k = dbl (M ^ k) := by
  induction k with
  | zero => simp [dbl_one]
  | succ k ih => rw [pow_succ, ih, dbl_mul, pow_succ]

theorem dbl_diagonal (d : V → ℚ) : dbl (diagonal d) = diagonal (Sum.elim d d) := by
  simp [dbl, fromBlocks_diagonal]

theorem aeval_dbl (A : Matrix V V ℚ) (p : ℚ[X]) : aeval (dbl A) p = dbl (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, dbl_add]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, dbl_pow, ← Algebra.smul_def, ← Algebra.smul_def, dbl_smul]

theorem dbl_mul_corona (M A : Matrix V V ℚ) : dbl M * corona A = fromBlocks (M * A) M M 0 := by
  simp [dbl, corona, fromBlocks_multiply]

theorem corona_mul_dbl (M A : Matrix V V ℚ) : corona A * dbl M = fromBlocks (A * M) M M 0 := by
  simp [dbl, corona, fromBlocks_multiply]

theorem corona_mul_self (A : Matrix V V ℚ) : corona A * corona A = dbl A * corona A + 1 := by
  rw [dbl_mul_corona, ← fromBlocks_one, fromBlocks_add]
  simp [corona, fromBlocks_multiply]

theorem corona_isUnit (A : Matrix V V ℚ) : IsUnit (corona A) := by
  have h : corona A * fromBlocks 0 1 1 (-A) = 1 := by
    simp [corona, fromBlocks_multiply]
  exact IsUnit.of_mul_eq_one _ h

theorem corona_conj {A R : Matrix V V ℚ} (h : Rᵀ * R = 1) :
    (dbl R)ᵀ * corona A * dbl R = corona (Rᵀ * A * R) := by
  rw [dbl_transpose, dbl_mul_corona]
  simp [dbl, corona, fromBlocks_multiply, h]

theorem mulVec_mem_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℚ}
    (hC : IsUnit C) {S : Submodule ℚ (n → ℚ)} (hS : ∀ x ∈ S, C *ᵥ x ∈ S) :
    ∀ x ∈ S, ∃ y ∈ S, C *ᵥ y = x := by
  have hinj : Function.Injective C.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.ker_eq_bot'.mpr fun x hx => by
      obtain ⟨u, rfl⟩ := hC
      have := congrArg (fun z => (u⁻¹ : (Matrix n n ℚ)ˣ).val *ᵥ z) hx
      simpa [mulVec_mulVec] using this
  have hle : S.map C.mulVecLin ≤ S := by
    rintro _ ⟨x, hx, rfl⟩; exact hS x hx
  have heq : S.map C.mulVecLin = S := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    exact (Submodule.equivMapOfInjective C.mulVecLin hinj S).finrank_eq.symm
  intro x hx
  rw [← heq] at hx
  obtain ⟨y, hy, e⟩ := hx
  exact ⟨y, hy, e⟩

theorem Cyclic.corona {A : Matrix V V ℚ} (h : Cyclic A) (hu : IsUnit A) : Cyclic (corona A) := by
  set C := LinkedSwitching.corona A with hCdef
  set S := Submodule.span ℚ (Set.range fun k : ℕ => (C ^ k) *ᵥ (1 : V ⊕ V → ℚ)) with hSdef
  have hone : (1 : V ⊕ V → ℚ) ∈ S := Submodule.subset_span ⟨0, by simp⟩
  have hC : ∀ x ∈ S, C *ᵥ x ∈ S := by
    intro x hx
    have : S ≤ S.comap C.mulVecLin := by
      conv_lhs => rw [hSdef]
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k + 1, by simp [pow_succ', mulVec_mulVec]⟩
    exact this hx
  have hD : ∀ x ∈ S, dbl A *ᵥ x ∈ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mulVec_mem_of_isUnit (corona_isUnit A) hC x hx
    have e : dbl A * C = C * C - 1 := by rw [hCdef, corona_mul_self]; abel
    rw [mulVec_mulVec, ← hCdef, e, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    exact Submodule.sub_mem _ (hC _ (hC _ hy)) hy
  have hdiag : ∀ y : V → ℚ, Sum.elim y y ∈ S := by
    let φ : (V → ℚ) →ₗ[ℚ] (V ⊕ V → ℚ) :=
      { toFun := fun y => Sum.elim y y
        map_add' := fun a b => by funext i; cases i <;> rfl
        map_smul' := fun a b => by funext i; cases i <;> rfl }
    have hle : Submodule.span ℚ (Set.range fun k : ℕ => (A ^ k) *ᵥ (1 : V → ℚ)) ≤ S.comap φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change Sum.elim ((A ^ k) *ᵥ (1 : V → ℚ)) ((A ^ k) *ᵥ (1 : V → ℚ)) ∈ S
      induction k with
      | zero =>
        convert hone using 1
        funext i; cases i <;> simp
      | succ k ih =>
        convert hD _ ih using 1
        rw [dbl, fromBlocks_mulVec]
        funext i; cases i <;> simp [pow_succ', mulVec_mulVec]
    intro y
    rw [h] at hle
    exact hle (Submodule.mem_top (x := y))
  have hleft : ∀ z : V → ℚ, Sum.elim z 0 ∈ S := by
    intro z
    obtain ⟨u, rfl⟩ := hu
    set y := (u⁻¹ : (Matrix V V ℚ)ˣ).val *ᵥ z with hy
    have hz : u.val *ᵥ y = z := by rw [hy, mulVec_mulVec]; simp
    have e := Submodule.sub_mem _ (hC _ (hdiag y)) (hdiag y)
    convert e using 1
    rw [hCdef, LinkedSwitching.corona, fromBlocks_mulVec]
    funext i; cases i <;> simp [hz]
  rw [Cyclic, eq_top_iff]
  intro x _
  have e : x = Sum.elim (fun i => x (Sum.inl i) - x (Sum.inr i)) 0
      + Sum.elim (fun i => x (Sum.inr i)) (fun i => x (Sum.inr i)) := by
    funext i; cases i <;> simp
  rw [e]
  exact Submodule.add_mem _ (hleft _) (hdiag _)

theorem sub_two_apply {n : Type*} (M N : Matrix n n ℚ) (i j : n) :
    (M - 2 • N) i j = M i j - 2 * N i j := by
  rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]; rfl

theorem Obstructed.corona {A E : Matrix V V ℚ} (h : Obstructed A E) :
    Obstructed (corona A) (dbl E) := by
  refine ⟨fun i => by cases i <;> exact h.1 _, ?_⟩
  intro W hW
  have h1 := h.2 (fun i => W (Sum.inl i)) (by
    intro i j hij
    have := hW (Sum.inl i) (Sum.inl j) hij
    rw [corona_mul_dbl, sub_two_apply] at this
    rw [sub_two_apply]
    exact this)
  have h2 : ∀ i, Fractional E i → (W (Sum.inl i) ↔ W (Sum.inr i)) := by
    intro i hi
    by_contra hij
    have := (hW (Sum.inl i) (Sum.inr i) hij).2
    rw [corona_mul_dbl, sub_two_apply] at this
    have hhalf := h.1 i
    simp only [LinkedSwitching.corona, fromBlocks_apply₁₂, Matrix.one_apply_eq] at this
    rcases this with e | e | e
    · exact hhalf (by linarith)
    · exact hi.1 (by linarith)
    · exact hi.2 (by linarith)
  have hf : ∀ i, (Fractional (dbl E) (Sum.inl i) ↔ Fractional E i) ∧
      (Fractional (dbl E) (Sum.inr i) ↔ Fractional E i) := fun i => ⟨Iff.rfl, Iff.rfl⟩
  intro i j hi hj
  rcases i with i | i <;> rcases j with j | j
  · exact h1 i j hi hj
  · exact (h1 i j hi hj).trans (h2 j hj)
  · exact (h2 i hi).symm.trans (h1 i j hi hj)
  · exact ((h2 i hi).symm.trans (h1 i j hi hj)).trans (h2 j hj)

theorem Split.corona {A R : Matrix V V ℚ} {F : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ}
    {D : Fin 3 → V → ℚ} (h : Split A R F E D) :
    Split (corona A) (dbl R) (fun k => twist (F k)) (fun k => dbl (E k))
      (fun k => Sum.elim (D k) (D k)) where
  symm := by simp [LinkedSwitching.corona, fromBlocks_transpose, h.symm]
  det := corona_isUnit A
  cyclic := h.cyclic.corona h.det
  monic k := (twist_monic_natDegree (h.monic k)).1
  degree := by
    simp only [(twist_monic_natDegree (h.monic _)).2, Fintype.card_sum]
    have := h.degree
    omega
  Esymm k := by rw [dbl_transpose, h.Esymm]
  comm k := by
    change dbl (E k) * LinkedSwitching.corona A = LinkedSwitching.corona A * dbl (E k)
    rw [dbl_mul_corona, corona_mul_dbl, (h.comm k).eq]
  sum := by rw [← dbl_add, ← dbl_add, h.sum, dbl_one]
  kill k := by
    have hc : Commute (dbl A) (LinkedSwitching.corona A) := by
      change dbl A * LinkedSwitching.corona A = LinkedSwitching.corona A * dbl A
      rw [dbl_mul_corona, corona_mul_dbl]
    rw [aeval_twist (F k) _ _ hc (corona_mul_self A), aeval_dbl, mul_assoc, dbl_mul, h.kill,
      dbl_zero, mul_zero]
  sign k v := by cases v <;> exact h.sign k _
  R_eq := by
    rw [← dbl_diagonal, ← dbl_diagonal, ← dbl_diagonal, dbl_mul, dbl_mul, dbl_mul, ← dbl_add,
      ← dbl_add, ← h.R_eq]
  R_orth := by rw [dbl_transpose, dbl_mul, h.R_orth, dbl_one]
  R_one := by
    have h1 : (1 : V ⊕ V → ℚ) ∘ Sum.inl = 1 := rfl
    have h2 : (1 : V ⊕ V → ℚ) ∘ Sum.inr = 1 := rfl
    rw [dbl, fromBlocks_mulVec, h1, h2, h.R_one]
    funext i; cases i <;> simp
  R_ne := by
    obtain ⟨i, j, a, b⟩ := h.R_ne
    exact ⟨Sum.inl i, Sum.inl j, a, b⟩
  obs k := (h.obs k).corona

end LinkedSwitching
