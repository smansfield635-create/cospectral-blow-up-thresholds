module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Two spectra determine the linear response: if the characteristic polynomials of two matrices agree, with
and without the row and column of a vertex, then so do the entries of all powers at that vertex, and hence
the entries of the exponentials. -/

open Matrix Polynomial

namespace BlowupThresholds.Response

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- The matrix with the row and column of `v` deleted. -/
def deleted {R : Type*} (A : Matrix V V R) (v : V) : Matrix {x // x ≠ v} {x // x ≠ v} R :=
  A.submatrix Subtype.val Subtype.val

/-- The diagonal entry of the adjugate is the determinant with that row and column deleted. -/
theorem adjugate_diag {R : Type*} [CommRing R] (M : Matrix V V R) (v : V) :
    M.adjugate v v = (deleted M v).det := by
  rw [adjugate_apply, twoBlockTriangular_det _ (fun i => i ≠ v)]
  · have h2 : (M.updateRow v (Pi.single v 1)).toBlock (fun i => ¬ i ≠ v) (fun i => ¬ i ≠ v) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i = v := not_not.mp hi
      have hj' : j = v := not_not.mp hj
      subst hi'; subst hj'
      simp [toBlock]
    rw [h2, det_one, mul_one]
    congr 1
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [toBlock, deleted, updateRow_ne hi]
  · intro i hi j hj
    have hi' : i = v := not_not.mp hi
    subst hi'
    simp [Pi.single_eq_of_ne hj]

theorem deleted_rev (A : Matrix V V ℝ) (v : V) :
    (1 - (X : ℝ[X]) • A.map C).adjugate v v = (deleted A v).charpolyRev := by
  rw [adjugate_diag, charpolyRev]
  congr 1
  ext1 ⟨i, hi⟩ ⟨j, hj⟩
  by_cases h : i = j
  · subst h; simp [deleted]
  · simp [deleted, one_apply_ne h, one_apply_ne (fun e => h (congrArg Subtype.val e) :
      (⟨i, hi⟩ : {x // x ≠ v}) ≠ ⟨j, hj⟩)]

/-- `det(1 - XA)` times the truncated generating function of the entries of the powers. -/
theorem genfun (A : Matrix V V ℝ) (v : V) (N : ℕ) :
    ∃ r : ℝ[X], A.charpolyRev * (∑ k ∈ Finset.range N, C ((A ^ k) v v) * X ^ k)
      = (deleted A v).charpolyRev + X ^ N * r := by
  set M : Matrix V V ℝ[X] := (X : ℝ[X]) • A.map C with hM
  have hpow : ∀ k, M ^ k = (X : ℝ[X]) ^ k • (A ^ k).map C := by
    intro k
    rw [hM, smul_pow]
    congr 1
    exact (map_pow (RingHom.mapMatrix (m := V) (C : ℝ →+* ℝ[X])) A k).symm
  have h1 : (1 - M) * ∑ k ∈ Finset.range N, M ^ k = 1 - M ^ N := mul_neg_geom_sum M N
  have h2 : (1 - M).det • ∑ k ∈ Finset.range N, M ^ k
      = (1 - M).adjugate - (1 - M).adjugate * M ^ N := by
    have := congrArg (fun Z => (1 - M).adjugate * Z) h1
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at this
    exact this
  have h3 := congrFun (congrFun h2 v) v
  refine ⟨-(((1 - M).adjugate * (A ^ N).map C) v v), ?_⟩
  rw [hpow N, Matrix.mul_smul] at h3
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul] at h3
  rw [deleted_rev] at h3
  have h4 : ∀ k, (M ^ k) v v = C ((A ^ k) v v) * X ^ k := by
    intro k; rw [hpow, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
  simp only [h4] at h3
  rw [charpolyRev, h3]; ring

theorem moments_eq (A : Matrix V V ℝ) (B : Matrix V' V' ℝ) (v : V) (w : V')
    (h1 : A.charpoly = B.charpoly) (h2 : (deleted A v).charpoly = (deleted B w).charpoly) (k : ℕ) :
    (A ^ k) v v = (B ^ k) w w := by
  obtain ⟨r, hr⟩ := genfun A v (k + 1)
  obtain ⟨s, hs⟩ := genfun B w (k + 1)
  rw [← reverse_charpoly, ← reverse_charpoly, h1, h2] at hr
  rw [← reverse_charpoly, ← reverse_charpoly] at hs
  set S := ∑ j ∈ Finset.range (k + 1), C ((A ^ j) v v) * (X : ℝ[X]) ^ j with hS
  set T := ∑ j ∈ Finset.range (k + 1), C ((B ^ j) w w) * (X : ℝ[X]) ^ j with hT
  have hd : (X : ℝ[X]) ^ (k + 1) ∣ B.charpoly.reverse * (S - T) :=
    ⟨r - s, by rw [mul_sub, hr, hs]; ring⟩
  have hnd : ¬ (X : ℝ[X]) ∣ B.charpoly.reverse := by
    rw [X_dvd_iff, reverse_charpoly, coeff_zero_eq_eval_zero, eval_charpolyRev]
    exact one_ne_zero
  have := prime_X.pow_dvd_of_dvd_mul_left _ hnd hd
  rw [X_pow_dvd_iff] at this
  have h := this k (Nat.lt_succ_self k)
  simp only [hS, hT, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
  simp at h
  linarith

open scoped Matrix.Norms.Operator in
theorem exp_entry (A : Matrix V V ℝ) (t : ℝ) (v : V) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) * (A ^ n) v v)
      (NormedSpace.exp (t • A) v v) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (Matrix.entryAddMonoidHom ℝ v v) (by exact continuous_id.matrix_elem v v)
  have e : (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) * (A ^ n) v v)
      = Matrix.entryAddMonoidHom ℝ v v ∘ fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • A) ^ n := by
    funext n
    simp [smul_pow, mul_assoc]
  rw [e]
  exact h

/-- The two spectra determine the linear response. -/
theorem exp_eq (A : Matrix V V ℝ) (B : Matrix V' V' ℝ) (v : V) (w : V')
    (h1 : A.charpoly = B.charpoly) (h2 : (deleted A v).charpoly = (deleted B w).charpoly) (t : ℝ) :
    NormedSpace.exp (t • A) v v = NormedSpace.exp (t • B) w w := by
  have h := exp_entry A t v
  simp only [moments_eq A B v w h1 h2] at h
  exact h.unique (exp_entry B t w)

end BlowupThresholds.Response
