module

public import LinkedSwitching.Split
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-! # The second graph `B = Rᵀ A R` -/

namespace LinkedSwitching

open Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Split

variable {A R : Matrix V V ℚ} {F : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ} {D : Fin 3 → V → ℚ}

theorem R_orth' (h : Split A R F E D) : R * Rᵀ = 1 := mul_eq_one_comm.mp h.R_orth

theorem pow_conj (h : Split A R F E D) (k : ℕ) : (Rᵀ * A * R) ^ k = Rᵀ * A ^ k * R := by
  induction k with
  | zero => simp [h.R_orth]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc Rᵀ * A ^ k * R * (Rᵀ * A * R) = Rᵀ * A ^ k * (R * Rᵀ) * A * R := by noncomm_ring
      _ = Rᵀ * (A ^ k * A) * R := by rw [h.R_orth']; noncomm_ring

theorem charpoly_conj (h : Split A R F E D) : (Rᵀ * A * R).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, h.R_orth', one_mul]

theorem cyclic_conj (h : Split A R F E D) : Cyclic (Rᵀ * A * R) := by
  have h1 : Rᵀ *ᵥ (1 : V → ℚ) = 1 := by
    conv_lhs => rw [← h.R_one]
    rw [mulVec_mulVec, h.R_orth, one_mulVec]
  unfold Cyclic
  have e : (Set.range fun k : ℕ => (Rᵀ * A * R) ^ k *ᵥ (1 : V → ℚ))
      = Rᵀ.mulVecLin '' (Set.range fun k : ℕ => A ^ k *ᵥ (1 : V → ℚ)) := by
    rw [← Set.range_comp]
    congr 1
    funext k
    rw [h.pow_conj, Function.comp_apply, mulVecLin_apply, ← mulVec_mulVec, h.R_one, ← mulVec_mulVec]
  rw [e, Submodule.span_image, h.cyclic, Submodule.map_top, LinearMap.range_eq_top]
  intro x
  exact ⟨R *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, h.R_orth, one_mulVec]⟩

/-- All closed-walk counts at every vertex agree. -/
theorem diag_pow (h : Split A R F E D) (hco : ∀ i j, i ≠ j → IsCoprime (F i) (F j)) (k : ℕ) (v : V) :
    ((Rᵀ * A * R) ^ k) v v = (A ^ k) v v := by
  have orth : ∀ i j, i ≠ j → E i * E j = 0 := by
    intro i j hij
    obtain ⟨a, b, hab⟩ := hco i j hij
    have e1 : aeval A (F i) * (E i * E j) = 0 := by rw [← mul_assoc, h.kill, zero_mul]
    have e2 : aeval A (F j) * (E i * E j) = 0 := by
      rw [← mul_assoc, (commute_aeval (h.comm i).symm (F j)).eq, mul_assoc, h.kill, mul_zero]
    have e := congrArg (fun p => aeval A p * (E i * E j)) hab
    simp only [map_add, map_mul, add_mul, map_one, one_mul] at e
    rw [mul_assoc, mul_assoc, e1, e2, mul_zero, mul_zero, add_zero] at e
    exact e.symm
  have sand : ∀ i j, i ≠ j → E i * A ^ k * E j = 0 := by
    intro i j hij
    rw [((h.comm i).pow_right k).eq, mul_assoc, orth i j hij, mul_zero]
  have hRt : Rᵀ = diagonal (D 0) * E 0 + diagonal (D 1) * E 1 + diagonal (D 2) * E 2 := by
    rw [h.R_eq]
    simp only [transpose_add, transpose_mul, diagonal_transpose, h.Esymm]
  have e : Rᵀ * A ^ k * R = diagonal (D 0) * (E 0 * A ^ k * E 0) * diagonal (D 0)
      + diagonal (D 1) * (E 1 * A ^ k * E 1) * diagonal (D 1)
      + diagonal (D 2) * (E 2 * A ^ k * E 2) * diagonal (D 2) := by
    have z : ∀ i j, i ≠ j →
        diagonal (D i) * E i * A ^ k * (E j * diagonal (D j)) = 0 := by
      intro i j hij
      calc diagonal (D i) * E i * A ^ k * (E j * diagonal (D j))
          = diagonal (D i) * (E i * A ^ k * E j) * diagonal (D j) := by noncomm_ring
        _ = 0 := by rw [sand i j hij]; simp
    rw [hRt]
    conv_lhs => rw [h.R_eq]
    simp only [add_mul, mul_add]
    rw [z 0 1 (by decide), z 0 2 (by decide), z 1 0 (by decide), z 1 2 (by decide),
      z 2 0 (by decide), z 2 1 (by decide)]
    noncomm_ring
  have hd : ∀ i, (diagonal (D i) * (E i * A ^ k * E i) * diagonal (D i)) v v
      = (E i * A ^ k * E i) v v := by
    intro i
    rw [mul_diagonal, diagonal_mul]
    rcases h.sign i v with a | a <;> rw [a] <;> ring
  have e' : A ^ k = E 0 * A ^ k * E 0 + E 1 * A ^ k * E 1 + E 2 * A ^ k * E 2 := by
    calc A ^ k = (E 0 + E 1 + E 2) * A ^ k * (E 0 + E 1 + E 2) := by rw [h.sum]; simp
      _ = _ := by
        simp only [add_mul, mul_add]
        rw [sand 0 1 (by decide), sand 0 2 (by decide), sand 1 0 (by decide), sand 1 2 (by decide),
          sand 2 0 (by decide), sand 2 1 (by decide)]
        abel
  rw [h.pow_conj, e, Matrix.add_apply, Matrix.add_apply, hd, hd, hd]
  conv_rhs => rw [e']
  rfl

/-- No permutation matrix carries `A` to `Rᵀ A R`. -/
theorem not_perm (h : Split A R F E D) (σ : Equiv.Perm V)
    (hσ : ∀ i j, (Rᵀ * A * R) (σ i) (σ j) = A i j) : False := by
  -- `P i j = 1` if `j = σ i`
  let P : Matrix V V ℚ := fun i j => if j = σ i then 1 else 0
  have hPv : ∀ x : V → ℚ, P *ᵥ x = fun i => x (σ i) := by
    intro x; funext i; simp [P, mulVec, dotProduct]
  have hPB : P * (Rᵀ * A * R) = A * P := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have e1 : ∑ l, P i l * (Rᵀ * A * R) l j = (Rᵀ * A * R) (σ i) j := by simp [P]
    have e2 : ∑ l, A i l * P l j = A i (σ.symm j) := by
      rw [Finset.sum_eq_single (σ.symm j)]
      · simp [P]
      · intro l _ hl
        have : j ≠ σ l := fun hj => hl (by rw [hj, Equiv.symm_apply_apply])
        simp [P, this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [e1, e2, ← hσ i (σ.symm j), Equiv.apply_symm_apply]
  have hc : Commute (P * Rᵀ - 1) A := by
    have e : P * Rᵀ * A = A * (P * Rᵀ) := by
      calc P * Rᵀ * A = P * Rᵀ * A * (R * Rᵀ) := by rw [h.R_orth', mul_one]
        _ = P * (Rᵀ * A * R) * Rᵀ := by noncomm_ring
        _ = A * (P * Rᵀ) := by rw [hPB, mul_assoc]
    change (P * Rᵀ - 1) * A = A * (P * Rᵀ - 1)
    rw [sub_mul, mul_sub, e, one_mul, mul_one]
  have h1 : Rᵀ *ᵥ (1 : V → ℚ) = 1 := by
    conv_lhs => rw [← h.R_one]
    rw [mulVec_mulVec, h.R_orth, one_mulVec]
  have h0 : (P * Rᵀ - 1) *ᵥ (1 : V → ℚ) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, h1, hPv, one_mulVec]; funext i; simp
  have hz := h.cyclic.eq_zero hc h0
  have hPR : P = R := by
    have : P * Rᵀ = 1 := sub_eq_zero.mp hz
    calc P = P * (Rᵀ * R) := by rw [h.R_orth, mul_one]
      _ = R := by rw [← mul_assoc, this, one_mul]
  obtain ⟨i, j, a, b⟩ := h.R_ne
  rw [← hPR] at a b
  by_cases hj : j = σ i <;> simp [P, hj] at a b

end Split

/-- The adjugate of `x - A` is an explicit polynomial expression in `A`, so its diagonal entries are
determined by the characteristic polynomial and the numbers of closed walks. -/
theorem adjugate_charmatrix_eq {A B : Matrix V V ℚ} (hp : A.charpoly = B.charpoly) (v : V)
    (h : ∀ k : ℕ, (A ^ k) v v = (B ^ k) v v) :
    (adjugate (charmatrix A)) v v = (adjugate (charmatrix B)) v v := by
  let Q : ℚ[X] → Matrix V V ℚ → Matrix V V ℚ[X] := fun p M =>
    ∑ i ∈ Finset.range (p.natDegree + 1), (C (p.coeff i)) •
      ∑ j ∈ Finset.range i, (X ^ j : ℚ[X]) • ((M ^ (i - 1 - j)).map C)
  have hQ : ∀ M : Matrix V V ℚ, adjugate (charmatrix M) = Q M.charpoly M := by
    intro M
    let x : Matrix V V ℚ[X] := (X : ℚ[X]) • 1
    let y : Matrix V V ℚ[X] := (C : ℚ →+* ℚ[X]).mapMatrix M
    have hxy : Commute x y := (Commute.one_left y).smul_left X
    have hch : charmatrix M = x - y := by
      change scalar V X - _ = _
      rw [scalar_apply, ← smul_one_eq_diagonal]
    have hterm : ∀ i, (x - y) * ∑ j ∈ Finset.range i, (X ^ j : ℚ[X]) • ((M ^ (i - 1 - j)).map C)
        = x ^ i - y ^ i := by
      intro i
      rw [← hxy.mul_geom_sum₂ i]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : x ^ j = (X ^ j : ℚ[X]) • (1 : Matrix V V ℚ[X]) := by
        simp only [x, smul_pow, one_pow]
      have e2 : y ^ (i - 1 - j) = (M ^ (i - 1 - j)).map C := by
        simp only [y]; rw [← map_pow]; rfl
      rw [e1, e2, smul_mul_assoc, one_mul]
    have h1 : charmatrix M * Q M.charpoly M = M.charpoly • (1 : Matrix V V ℚ[X]) := by
      rw [hch]
      simp only [Q]
      rw [Finset.mul_sum]
      have e : ∀ i ∈ Finset.range (M.charpoly.natDegree + 1),
          (x - y) * (C (M.charpoly.coeff i) •
            ∑ j ∈ Finset.range i, (X ^ j : ℚ[X]) • ((M ^ (i - 1 - j)).map C))
          = (C (M.charpoly.coeff i) * X ^ i) • (1 : Matrix V V ℚ[X])
            - (C : ℚ →+* ℚ[X]).mapMatrix (M.charpoly.coeff i • M ^ i) := by
        intro i _
        rw [mul_smul_comm, hterm, smul_sub]
        congr 1
        · simp only [x, smul_pow, one_pow, smul_smul]
        · simp only [y]; rw [← map_pow]
          ext a b
          simp
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum,
        ← aeval_eq_sum_range, aeval_self_charpoly, map_zero, sub_zero]
      congr 1
      simp_rw [C_mul_X_pow_eq_monomial]
      exact (as_sum_range M.charpoly).symm
    have h2 : charmatrix M * adjugate (charmatrix M) = M.charpoly • (1 : Matrix V V ℚ[X]) :=
      mul_adjugate _
    have h3 : charmatrix M * (adjugate (charmatrix M) - Q M.charpoly M) = 0 := by
      rw [mul_sub, h1, h2, sub_self]
    have h4 : M.charpoly • (adjugate (charmatrix M) - Q M.charpoly M) = 0 := by
      have := congrArg (fun N => adjugate (charmatrix M) * N) h3
      simp only [mul_zero] at this
      rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
      exact this
    exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left M.charpoly_monic.ne_zero)
  rw [hQ A, hQ B, hp]
  simp only [Q, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, h]

theorem charpoly_deleteVertex (A : Matrix V V ℚ) (v : V) :
    (deleteVertex A v).charpoly = (adjugate (charmatrix A)) v v := by
  rw [adjugate_apply, twoBlockTriangular_det _ (fun i => i ≠ v)]
  · have h1 : (toBlock ((charmatrix A).updateRow v (Pi.single v 1)) (fun i => ¬ i ≠ v) fun i => ¬ i ≠ v).det
        = 1 := by
      have : Unique {i // ¬ i ≠ v} := ⟨⟨⟨v, by simp⟩⟩, fun i => Subtype.ext (not_not.mp i.2)⟩
      rw [det_unique]
      have h2 : ((default : {i // ¬ i ≠ v}) : V) = v := not_not.mp (default : {i // ¬ i ≠ v}).2
      simp [h2]
    rw [h1, mul_one]
    unfold Matrix.charpoly
    congr 1
    refine Matrix.ext fun i j => ?_
    have hi : (i : V) ≠ v := i.2
    rw [toBlock_apply, updateRow_ne hi]
    by_cases hij : i = j
    · subst hij; simp [deleteVertex]
    · have : (i : V) ≠ j := fun h => hij (Subtype.ext h)
      rw [charmatrix_apply_ne _ _ _ hij, charmatrix_apply_ne _ _ _ this]; rfl
  · intro i hi j hj
    have : i = v := not_not.mp hi
    subst this
    rw [updateRow_self, Pi.single_eq_of_ne hj]

theorem Split.sameData {A R : Matrix V V ℚ} {F : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ}
    {D : Fin 3 → V → ℚ} (h : Split A R F E D) (hco : ∀ i j, i ≠ j → IsCoprime (F i) (F j)) :
    SameData A (Rᵀ * A * R) := by
  refine ⟨h.charpoly_conj.symm, fun v => ?_⟩
  rw [charpoly_deleteVertex, charpoly_deleteVertex]
  exact adjugate_charmatrix_eq h.charpoly_conj.symm v fun k => (h.diag_pow hco k v).symm

end LinkedSwitching
