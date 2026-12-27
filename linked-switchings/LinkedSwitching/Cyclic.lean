module

public import LinkedSwitching.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! # Matrices for which the all-ones vector is cyclic -/

namespace LinkedSwitching

open Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℚ}

/-- The vectors `A ^ k 1` span the whole space. -/
def Cyclic (A : Matrix V V ℚ) : Prop :=
  Submodule.span ℚ (Set.range fun k : ℕ => (A ^ k) *ᵥ (1 : V → ℚ)) = ⊤

theorem Cyclic.eq_zero (h : Cyclic A) {M : Matrix V V ℚ} (hc : Commute M A)
    (h1 : M *ᵥ (1 : V → ℚ) = 0) : M = 0 := by
  have hk : ∀ x : V → ℚ, x ∈ LinearMap.ker M.mulVecLin := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range fun k : ℕ => (A ^ k) *ᵥ (1 : V → ℚ)) := by
      rw [h]; trivial
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
    rw [mulVec_mulVec, (hc.pow_right k).eq, ← mulVec_mulVec, h1, mulVec_zero]
  ext i j
  have := congrFun (LinearMap.mem_ker.mp (hk (Pi.single j 1))) i
  simpa using this

theorem Cyclic.card_le (h : Cyclic A) {q : ℚ[X]} (hq : q ≠ 0) (h0 : aeval A q = 0) :
    Fintype.card V ≤ q.natDegree := by
  let φ : ℚ[X] →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun p => aeval A p *ᵥ (1 : V → ℚ)
      map_add' := fun p r => by rw [map_add, add_mulVec]
      map_smul' := fun c p => by rw [map_smul, smul_mulVec]; rfl }
  have hs : Function.Surjective (φ.domRestrict (degreeLT ℚ q.natDegree)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← h, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : ((X : ℚ[X]) ^ k % q) ∈ degreeLT ℚ q.natDegree := by
      rw [mem_degreeLT, ← degree_eq_natDegree hq]
      exact EuclideanDomain.mod_lt (X ^ k : ℚ[X]) hq
    refine ⟨⟨_, hmem⟩, ?_⟩
    · change aeval A ((X : ℚ[X]) ^ k % q) *ᵥ (1 : V → ℚ) = _
      have : aeval A ((X : ℚ[X]) ^ k % q) = A ^ k := by
        have e := congrArg (aeval A) (EuclideanDomain.div_add_mod ((X : ℚ[X]) ^ k) q)
        rw [map_add, map_mul, h0, zero_mul, zero_add, map_pow, aeval_X] at e
        exact e
      rw [this]
  have := LinearMap.finrank_le_finrank_of_surjective hs
  rwa [Module.finrank_fintype_fun_eq_card, (degreeLTEquiv ℚ q.natDegree).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this

theorem Cyclic.charpoly_eq (h : Cyclic A) {q : ℚ[X]} (hq : q.Monic) (h0 : aeval A q = 0)
    (hd : q.natDegree = Fintype.card V) : A.charpoly = q := by
  by_contra hne
  have h1 : A.charpoly - q ≠ 0 := sub_ne_zero.mpr hne
  have h2 : aeval A (A.charpoly - q) = 0 := by rw [map_sub, aeval_self_charpoly, h0, sub_zero]
  have h3 := h.card_le h1 h2
  have h4 : (A.charpoly - q).degree < A.charpoly.degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree A.charpoly_monic.ne_zero, degree_eq_natDegree hq.ne_zero, hd,
        A.charpoly_natDegree_eq_dim]
    · exact A.charpoly_monic.ne_zero
    · rw [A.charpoly_monic.leadingCoeff, hq.leadingCoeff]
  have h5 := natDegree_lt_natDegree h1 h4
  rw [A.charpoly_natDegree_eq_dim] at h5
  omega

theorem Cyclic.controllable (h : Cyclic A) : Controllable A := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [← h, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hq := A.charpoly_monic
    have h1 : aeval A (X ^ k %ₘ A.charpoly) = A ^ k := by
      have e := congrArg (aeval A) (modByMonic_add_div (X ^ k) A.charpoly)
      rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_pow, aeval_X] at e
      exact e
    simp only [SetLike.mem_coe]
    rw [← h1]
    by_cases hc : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
      rw [Subsingleton.elim (aeval A (X ^ k %ₘ A.charpoly) *ᵥ (1 : V → ℚ)) 0]
      exact Submodule.zero_mem _
    have h2 : (X ^ k %ₘ A.charpoly).natDegree < Fintype.card V := by
      have := natDegree_modByMonic_lt (X ^ k) hq (by
        intro h; have := A.charpoly_natDegree_eq_dim; rw [h, natDegree_one] at this; omega)
      rwa [A.charpoly_natDegree_eq_dim] at this
    rw [aeval_eq_sum_range' h2, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
  · simp

end LinkedSwitching
