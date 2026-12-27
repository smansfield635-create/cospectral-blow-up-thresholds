module

public import BlowupThresholds.Cauer
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Determinants of the star and of the chain. -/

open Matrix Polynomial

namespace BlowupThresholds.Dets

theorem bordered {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin n → ℝ)
    (h : ∀ i : Fin n, ∑ j : Fin n, A i.succ j.succ * x j = A i.succ 0) :
    A.det = (A 0 0 - ∑ j : Fin n, A 0 j.succ * x j) * (A.submatrix Fin.succ Fin.succ).det := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then (Fin.cons 0 (fun i => -x i) : Fin (n+1) → ℝ) i else 0
  have hU : U.det = 1 := by
    rw [Matrix.det_of_lowerTriangular U]
    · simp [U]
    · intro i j hij
      have hij' : i < j := hij
      simp only [U, Matrix.of_apply]
      rw [if_neg hij'.ne, if_neg (Fin.pos_of_ne_zero (by
        rintro rfl; exact absurd hij' (Fin.not_lt_zero _))).ne']
  have c0 : ∀ i, (A * U) i 0 = A i 0 - ∑ j : Fin n, A i j.succ * x j := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [U, Fin.succ_ne_zero, sub_eq_add_neg]
  have c1 : ∀ i (j : Fin n), (A * U) i j.succ = A i j.succ := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [U]
    · intro k _ hk
      simp [U, hk, Fin.succ_ne_zero]
    · simp
  have e : A.det = (A * U).det := by rw [Matrix.det_mul, hU, mul_one]
  rw [e, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have z : ∀ i : Fin n, (A * U) i.succ 0 = 0 := fun i => by rw [c0, h i, sub_self]
  simp only [z, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [c0]
  have : (A * U).submatrix (Fin.succAbove 0) Fin.succ = A.submatrix Fin.succ Fin.succ := by
    ext i j; simp [c1]
  rw [this]; simp

noncomputable def Pe (l : List (ℚ × ℚ) → ℚ[X] × ℚ[X]) (c : List (ℚ × ℚ)) (s : ℝ) : ℝ := aeval s (l c).1
noncomputable def Qe (l : List (ℚ × ℚ) → ℚ[X] × ℚ[X]) (c : List (ℚ × ℚ)) (s : ℝ) : ℝ := aeval s (l c).2

/-- total weight at the head of the chain -/
def hd (c : List (ℚ × ℚ)) : ℝ := ((c.getD 0 (0, 0)).2 : ℝ)

noncomputable def chM (c : List (ℚ × ℚ)) (s : ℝ) : Matrix (Fin c.length) (Fin c.length) ℝ :=
  Matrix.of fun i j =>
    if i = j then s + ((c.get i).2 : ℝ) / (c.get i).1 + hd (c.drop (i + 1)) / (c.get i).1
    else if (j : ℕ) + 1 = i then -((c.get i).2 : ℝ) / (c.get i).1
    else if (i : ℕ) + 1 = j then -((c.get j).2 : ℝ) / (c.get i).1 else 0

theorem chM_lo {c : List (ℚ × ℚ)} {s : ℝ} {i j : Fin c.length} (h : (j : ℕ) + 1 = i) :
    chM c s i j = -((c.get i).2 : ℝ) / (c.get i).1 := by
  have : i ≠ j := by rintro rfl; omega
  simp [chM, this, h]

theorem chM_hi {c : List (ℚ × ℚ)} {s : ℝ} {i j : Fin c.length} (h : (i : ℕ) + 1 = j) :
    chM c s i j = -((c.get j).2 : ℝ) / (c.get i).1 := by
  have h1 : i ≠ j := by rintro rfl; omega
  have h2 : ¬ (j : ℕ) + 1 = i := by omega
  simp only [chM, Matrix.of_apply]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h]

theorem chM_off {c : List (ℚ × ℚ)} {s : ℝ} {i j : Fin c.length} (h : i ≠ j)
    (h1 : ¬ (j : ℕ) + 1 = i) (h2 : ¬ (i : ℕ) + 1 = j) : chM c s i j = 0 := by
  simp only [chM, Matrix.of_apply]
  rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2]

theorem hd_sum (c : List (ℚ × ℚ)) (f : Fin c.length → ℝ) (y : ℝ) :
    y * hd c - ∑ j : Fin c.length, (if (j : ℕ) = 0 then ((c.get j).2 : ℝ) * f j else 0)
      = ∑ j : Fin c.length, if (j : ℕ) = 0 then ((c.get j).2 : ℝ) * (y - f j) else 0 := by
  cases c with
  | nil => simp [hd]
  | cons p c =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, if_true, Fin.val_succ,
      Nat.succ_ne_zero, if_false, Finset.sum_const_zero, add_zero]
    simp [hd]; ring

/-- Response and determinant of the chain. -/
theorem chain_solve (c : List (ℚ × ℚ)) {s : ℝ} (hs : 0 < s) (hc : Cauer.Pos c) :
    0 < Qe Cauer.chainPQ c s ∧ 0 ≤ Pe Cauer.chainPQ c s ∧ ∃ x : Fin c.length → ℝ,
      (∀ i, ∑ j, chM c s i j * x j
        = if (i : ℕ) = 0 then ((c.get i).2 : ℝ) / (c.get i).1 else 0) ∧
      (hd c - ∑ j : Fin c.length, if (j : ℕ) = 0 then ((c.get j).2 : ℝ) * x j else 0)
        * Qe Cauer.chainPQ c s = Pe Cauer.chainPQ c s ∧
      (chM c s).det * ((c.map fun p => (p.1 : ℝ)).prod) = Qe Cauer.chainPQ c s := by
  induction c with
  | nil => exact ⟨by simp [Qe, Cauer.chainPQ], by simp [Pe, Cauer.chainPQ], fun i => 0,
      fun i => i.elim0, by simp [Pe, Cauer.chainPQ, hd], by simp [Qe, Cauer.chainPQ]⟩
  | cons p c ih =>
    obtain ⟨S, k⟩ := p
    obtain ⟨hS, hk⟩ := hc (S, k) List.mem_cons_self
    have hS : (0 : ℝ) < S := by exact_mod_cast hS
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨q0, p0, x, h1, h2, h3⟩ := ih fun q hq => hc q (List.mem_cons_of_mem _ hq)
    set Q := Qe Cauer.chainPQ c s with hQ
    set P := Pe Cauer.chainPQ c s with hP
    have eQ : Qe Cauer.chainPQ ((S, k) :: c) s = (k + S * s) * Q + P := by
      simp only [Qe, Cauer.chainPQ, map_add, map_mul, aeval_C, aeval_X, hQ, hP, Pe]; simp
    have eP : Pe Cauer.chainPQ ((S, k) :: c) s = k * (S * s * Q + P) := by
      simp only [Pe, Cauer.chainPQ, map_add, map_mul, aeval_C, aeval_X, hQ, hP, Qe]; simp
    set F := hd c - ∑ j : Fin c.length, if (j : ℕ) = 0 then ((c.get j).2 : ℝ) * x j else 0 with hF
    have F0 : 0 ≤ F := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) q0
      linarith
    have den : 0 < k + S * s + F := by positivity
    have qp : 0 < Qe Cauer.chainPQ ((S, k) :: c) s := by rw [eQ]; positivity
    set x₁ : ℝ := k / (k + S * s + F) with hx₁
    -- entries of the bigger matrix
    have a00 : chM ((S, k) :: c) s 0 0 = s + k / S + hd c / S := by simp [chM]
    have a0 : ∀ j : Fin c.length, chM ((S, k) :: c) s 0 j.succ
        = if (j : ℕ) = 0 then -((c.get j).2 : ℝ) / S else 0 := by
      intro j
      have v : ((j.succ : Fin (c.length + 1)) : ℕ) = j + 1 := rfl
      by_cases hj : (j : ℕ) = 0
      · rw [ite_eq_left hj]
        exact chM_hi (c := (S, k) :: c) (i := (0 : Fin (c.length + 1))) (j := j.succ)
          (by rw [v, Fin.val_zero]; omega)
      · rw [ite_eq_right hj]
        exact chM_off (c := (S, k) :: c) (i := (0 : Fin (c.length + 1))) (j := j.succ)
          (Fin.succ_ne_zero j).symm (by rw [v, Fin.val_zero]; omega) (by rw [v, Fin.val_zero]; omega)
    have a1 : ∀ i : Fin c.length, chM ((S, k) :: c) s i.succ 0
        = if (i : ℕ) = 0 then -((c.get i).2 : ℝ) / (c.get i).1 else 0 := by
      intro i
      have v : ((i.succ : Fin (c.length + 1)) : ℕ) = i + 1 := rfl
      by_cases hi : (i : ℕ) = 0
      · rw [ite_eq_left hi]
        exact chM_lo (c := (S, k) :: c) (i := i.succ) (j := (0 : Fin (c.length + 1)))
          (by rw [v, Fin.val_zero]; omega)
      · rw [ite_eq_right hi]
        exact chM_off (c := (S, k) :: c) (i := i.succ) (j := (0 : Fin (c.length + 1)))
          (Fin.succ_ne_zero i) (by rw [v, Fin.val_zero]; omega) (by rw [v, Fin.val_zero]; omega)
    have a2 : ∀ i j : Fin c.length, chM ((S, k) :: c) s i.succ j.succ = chM c s i j := by
      intro i j
      simp [chM]
    have sub : (chM ((S, k) :: c) s).submatrix Fin.succ Fin.succ = chM c s := by
      ext i j; exact a2 i j
    have sum0 : ∑ j : Fin c.length, (if (j : ℕ) = 0 then -((c.get j).2 : ℝ) / S else 0) * x j
        = (F - hd c) / S := by
      rw [hF, sub_sub_cancel_left, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    refine ⟨qp, by rw [eP]; positivity, Fin.cons x₁ (fun j => x₁ * x j), ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · erw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, a00, a0]
        have : ∑ j : Fin c.length, (if (j : ℕ) = 0 then -((c.get j).2 : ℝ) / S else 0) * (x₁ * x j)
            = x₁ * ((F - hd c) / S) := by
          rw [← sum0, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        simp only [Fin.val_zero, if_true, List.get_cons_zero]
        rw [hx₁]; field_simp; ring
      · erw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, a1, a2]
        have : ∑ j : Fin c.length, chM c s i j * (x₁ * x j)
            = x₁ * if (i : ℕ) = 0 then ((c.get i).2 : ℝ) / (c.get i).1 else 0 := by
          rw [← h1 i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        simp only [Fin.val_succ, Nat.succ_ne_zero, if_false]
        split_ifs <;> ring
    · erw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false,
        Finset.sum_const_zero, add_zero, Fin.cons_zero, List.get_cons_zero]
      have : hd ((S, k) :: c) = k := by simp [hd]
      rw [this, eQ, eP, ← h2, hx₁]
      field_simp; ring
    · have b := bordered (chM ((S, k) :: c) s) (fun j => -x j) (by
        intro i
        rw [a1]
        have : ∑ j : Fin c.length, chM ((S, k) :: c) s i.succ j.succ * -x j
            = -∑ j : Fin c.length, chM c s i j * x j := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [a2]; ring
        rw [this, h1]
        split_ifs <;> ring)
      rw [b, sub, a00]
      have : ∑ j : Fin c.length, chM ((S, k) :: c) s 0 j.succ * -x j = -((F - hd c) / S) := by
        rw [← sum0, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [a0]; ring
      rw [this, List.map_cons, List.prod_cons, eQ, ← h2, ← h3]
      field_simp; ring

/-- Response and determinant of the star. -/
theorem star_solve (c : List (ℚ × ℚ)) {s : ℝ} (hs : 0 < s) (hc : Cauer.Pos c) :
    ∏ j : Fin c.length, (s + ((c.get j).2 : ℝ)) = Qe Cauer.starPQ c s ∧
    (∑ j : Fin c.length, ((c.get j).1 : ℝ) * (c.get j).2
      - ∑ j : Fin c.length, ((c.get j).1 : ℝ) * (c.get j).2 * ((c.get j).2 / (s + (c.get j).2)))
      * Qe Cauer.starPQ c s = Pe Cauer.starPQ c s := by
  induction c with
  | nil => simp [Qe, Pe, Cauer.starPQ]
  | cons p c ih =>
    obtain ⟨N, μ⟩ := p
    obtain ⟨hN, hμ⟩ := hc (N, μ) List.mem_cons_self
    have hμ : (0 : ℝ) < μ := by exact_mod_cast hμ
    obtain ⟨h1, h2⟩ := ih fun q hq => hc q (List.mem_cons_of_mem _ hq)
    have eQ : Qe Cauer.starPQ ((N, μ) :: c) s = (s + μ) * Qe Cauer.starPQ c s := by
      simp [Qe, Cauer.starPQ]
    have eP : Pe Cauer.starPQ ((N, μ) :: c) s = Pe Cauer.starPQ c s * (s + μ)
        + N * μ * s * Qe Cauer.starPQ c s := by
      simp [Qe, Pe, Cauer.starPQ]
    constructor
    · erw [Fin.prod_univ_succ]
      simp only [List.get_cons_zero, List.get_cons_succ]
      rw [eQ, ← h1]; rfl
    · have e : ∀ f : Fin ((N, μ) :: c).length → ℝ,
          ∑ j, f j = f (0 : Fin (c.length + 1)) + ∑ j : Fin c.length, f j.succ :=
        fun f => Fin.sum_univ_succ f
      rw [e, e]
      show ((N : ℝ) * μ + ∑ j : Fin c.length, ((c.get j).1 : ℝ) * (c.get j).2
        - ((N : ℝ) * μ * (μ / (s + μ)) + ∑ j : Fin c.length,
          ((c.get j).1 : ℝ) * (c.get j).2 * ((c.get j).2 / (s + (c.get j).2)))) * _ = _
      rw [eQ, eP, ← h2]
      generalize ∑ j : Fin c.length, ((c.get j).1 : ℝ) * (c.get j).2 = a
      generalize ∑ j : Fin c.length,
        ((c.get j).1 : ℝ) * (c.get j).2 * ((c.get j).2 / (s + (c.get j).2)) = b
      have : s + (μ : ℝ) ≠ 0 := by positivity
      field_simp
      ring

end BlowupThresholds.Dets
