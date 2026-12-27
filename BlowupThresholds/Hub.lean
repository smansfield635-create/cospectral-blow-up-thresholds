module

public import BlowupThresholds.Dets
public import BlowupThresholds.Net
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! From the group matrices to the spectra of the graphs. -/

open Matrix Polynomial

namespace BlowupThresholds.Hub

theorem bordered' {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (h21 : ∀ i : Fin n, A i.succ.succ (Fin.succ 0) = 0) :
    (A.submatrix Fin.succ Fin.succ).det
      = A (Fin.succ 0) (Fin.succ 0) *
        (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
  rw [Dets.bordered (A.submatrix Fin.succ Fin.succ) (fun _ => 0)]
  · simp [Matrix.submatrix_submatrix, Function.comp_def]
  · intro i
    simp only [mul_zero, Finset.sum_const_zero, Matrix.submatrix_apply]
    exact (h21 i).symm

/-- Determinants of a root with a reservoir and further groups. -/
theorem hub {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) {s m κ : ℝ} (hs : 0 < s)
    {ρ τ x : Fin n → ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (h00 : A 0 0 = s + (m + κ)) (h01 : A 0 1 = -m) (h0 : ∀ j : Fin n, A 0 j.succ.succ = -ρ j)
    (h10 : A 1 0 = -1) (h11 : A 1 1 = s + 1) (h1 : ∀ j : Fin n, A 1 j.succ.succ = 0)
    (h20 : ∀ i : Fin n, A i.succ.succ 0 = -τ i) (h21 : ∀ i : Fin n, A i.succ.succ 1 = 0)
    (h2 : ∀ i j : Fin n, A i.succ.succ j.succ.succ = N i j)
    (hx : ∀ i, ∑ j, N i j * x j = τ i) :
    (A.submatrix Fin.succ Fin.succ).det = (s + 1) * N.det ∧
    A.det = (s + (m + κ) - m / (s + 1) - ∑ j, ρ j * x j) * ((s + 1) * N.det) := by
  have s1 : s + 1 ≠ 0 := by positivity
  have one : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
  rw [one] at h01 h10 h11 h1 h21
  have hm : (A.submatrix Fin.succ Fin.succ).det = (s + 1) * N.det := by
    rw [bordered' A h21, h11]
    congr 2
    ext i j; exact h2 i j
  refine ⟨hm, ?_⟩
  rw [Dets.bordered A (Fin.cons (-1 / (s + 1)) fun j => -x j), hm, h00, Fin.sum_univ_succ]
  · simp only [Fin.cons_zero, Fin.cons_succ, h01, h0, neg_mul_neg]
    congr 1
    ring
  · intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h11, h10]
      simp only [h1, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · rw [h21, h20]
      simp only [h2, mul_neg, Finset.sum_neg_distrib, hx]
      ring

variable {n : ℕ}

/-- Weight from a group to all others. -/
def deg (q : Fin (n + 1) → ℕ) (W₀ : Fin (n + 1) → Fin (n + 1) → ℝ) (g : Fin (n + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.erase g, Net.M q W₀ g k

/-- Fill the groups with edges so that every total weight is `D`. -/
noncomputable def fill (q : Fin (n + 1) → ℕ) (W₀ : Fin (n + 1) → Fin (n + 1) → ℝ) (D : ℝ)
    (g k : Fin (n + 1)) : ℝ := if g = k then (D - deg q W₀ g) / q g else W₀ g k

/-- `s` plus the Laplacian on the groups. -/
def K (q : Fin (n + 1) → ℕ) (W₀ : Fin (n + 1) → Fin (n + 1) → ℝ) (s : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun g k => if g = k then s + deg q W₀ g else -Net.M q W₀ g k

variable {q : Fin (n + 1) → ℕ} {W₀ : Fin (n + 1) → Fin (n + 1) → ℝ} {D : ℝ}

theorem fill_symm (h : ∀ g k, W₀ g k = W₀ k g) (g k) : fill q W₀ D g k = fill q W₀ D k g := by
  unfold fill
  by_cases e : g = k
  · subst e; rfl
  · rw [if_neg e, if_neg (Ne.symm e), h]

theorem fill_nonneg (h : ∀ g k, 0 ≤ W₀ g k) (hD : ∀ g, deg q W₀ g ≤ D) (g k) :
    0 ≤ fill q W₀ D g k := by
  unfold fill
  split_ifs
  · exact div_nonneg (sub_nonneg.2 (hD g)) (Nat.cast_nonneg _)
  · exact h g k

theorem M_fill {g k : Fin (n + 1)} (h : g ≠ k) :
    Net.M q (fill q W₀ D) g k = Net.M q W₀ g k := by simp [Net.M, fill, h]

theorem deg_fill (g : Fin (n + 1)) :
    ∑ k ∈ Finset.univ.erase g, Net.M q (fill q W₀ D) g k = deg q W₀ g :=
  Finset.sum_congr rfl fun _ hk => M_fill (Finset.ne_of_mem_erase hk).symm

theorem fill_row (hq : ∀ g, 0 < q g) (g) : ∑ k, Net.M q (fill q W₀ D) g k = D := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), deg_fill]
  have : (q g : ℝ) ≠ 0 := by exact_mod_cast (hq g).ne'
  simp only [Net.M, fill, if_true]
  field_simp; ring

theorem eval_U {U : Type*} [Fintype U] [DecidableEq U] (p : U → Fin (n + 1))
    (W : Fin (n + 1) → Fin (n + 1) → ℝ) (D s : ℝ) :
    (Matrix.scalar U D - Matrix.of fun x y => W (p x) (p y)).charpoly.eval (-s) * (s + D) ^ (n + 1)
      = (-1) ^ Fintype.card U * (s + D) ^ Fintype.card U *
        (Matrix.scalar (Fin (n + 1)) (s + D) - Matrix.of fun g k : Fin (n + 1) =>
          (Fintype.card {x // p x = g} : ℝ) * W g k).det := by
  have h := congrArg (Polynomial.eval (s + D)) (Net.charpoly_E p W)
  simp only [eval_mul, eval_pow, eval_X, Fintype.card_fin, Matrix.eval_charpoly] at h
  rw [Matrix.eval_charpoly]
  have e : Matrix.scalar U (-s) - (Matrix.scalar U D - Matrix.of fun x y => W (p x) (p y))
      = -(Matrix.scalar U (s + D) - Matrix.of fun x y => W (p x) (p y)) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    split_ifs <;> ring
  rw [e, Matrix.det_neg, mul_assoc, mul_assoc, ← h]
  ring

theorem card_fibre (g : Fin (n + 1)) : Fintype.card {x : Net.V q // x.1 = g} = q g := by
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv' g), Fintype.card_fin]
where
  Equiv.sigmaFiberEquiv' (g : Fin (n + 1)) : {x : Net.V q // x.1 = g} ≃ Fin (q g) :=
    { toFun := fun x => x.2 ▸ x.1.2
      invFun := fun i => ⟨⟨g, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨g, i⟩, rfl⟩; rfl
      right_inv := fun i => rfl }

/-- Spectrum of the whole graph. -/
theorem lap_eval (hsym : ∀ g k, W₀ g k = W₀ k g) (hq : ∀ g, 0 < q g) (s : ℝ) :
    (Net.lap (Net.wt q (fill q W₀ D))).charpoly.eval (-s) * (s + D) ^ (n + 1)
      = (-1) ^ Fintype.card (Net.V q) * (s + D) ^ Fintype.card (Net.V q) * (K q W₀ s).det := by
  rw [Net.lap_eq (fill_row hq)]
  have := eval_U (fun x : Net.V q => x.1) (fill q W₀ D) D s
  rw [Net.E, this, ← Matrix.det_transpose (K q W₀ s)]
  congr 2
  ext g k
  rw [Matrix.transpose_apply]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, K,
    card_fibre]
  have hq' : (q g : ℝ) ≠ 0 := by exact_mod_cast (hq g).ne'
  by_cases e : g = k
  · subst e; simp only [if_true, fill]; field_simp; ring
  · rw [if_neg e, if_neg (Ne.symm e), fill, if_neg e, Net.M, hsym g k]; ring

/-- Spectrum with the root deleted. -/
theorem root_eval (hsym : ∀ g k, W₀ g k = W₀ k g) (hq : ∀ g, 0 < q g) (hq0 : q 0 = 1)
    (r : Fin (q 0)) {s : ℝ} (hs : s + D ≠ 0) :
    ((Net.lap (Net.wt q (fill q W₀ D))).submatrix
        (Subtype.val : {x : Net.V q // x ≠ ⟨0, r⟩} → Net.V q) Subtype.val).charpoly.eval (-s)
        * (s + D) ^ n
      = (-1) ^ (Fintype.card (Net.V q) - 1) * (s + D) ^ (Fintype.card (Net.V q) - 1) *
        ((K q W₀ s).submatrix Fin.succ Fin.succ).det := by
  rw [Net.lap_eq (fill_row hq)]
  have e1 : (Matrix.scalar (Net.V q) D - Net.E q (fill q W₀ D)).submatrix
      (Subtype.val : {x : Net.V q // x ≠ ⟨0, r⟩} → Net.V q) Subtype.val
      = Matrix.scalar {x : Net.V q // x ≠ ⟨0, r⟩} D
        - Matrix.of fun x y : {x : Net.V q // x ≠ ⟨0, r⟩} => fill q W₀ D x.1.1 y.1.1 := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Net.E, Subtype.ext_iff]
  have cU : Fintype.card {x : Net.V q // x ≠ ⟨0, r⟩} = Fintype.card (Net.V q) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h := eval_U (fun x : {x : Net.V q // x ≠ ⟨0, r⟩} => x.1.1) (fill q W₀ D) D s
  rw [e1]
  rw [cU] at h
  have sub1 : ∀ a b : Fin (q 0), a = b := fun a b => by
    apply Fin.ext; have := a.2; have := b.2; omega
  have c0 : Fintype.card {x : {x : Net.V q // x ≠ ⟨0, r⟩} // x.1.1 = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨⟨⟨g, i⟩, hx⟩, hg⟩
    simp only at hg
    subst hg
    exact hx (by rw [sub1 i r])
  have c1 : ∀ g : Fin n, Fintype.card {x : {x : Net.V q // x ≠ ⟨0, r⟩} // x.1.1 = g.succ}
      = q g.succ := by
    intro g
    rw [← card_fibre (q := q) g.succ]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => by
          have := x.2; rw [h] at this; exact (Fin.succ_ne_zero g) this.symm⟩, x.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  have key : (Matrix.scalar (Fin (n + 1)) (s + D) - Matrix.of fun g k : Fin (n + 1) =>
      (Fintype.card {x : {x : Net.V q // x ≠ ⟨0, r⟩} // x.1.1 = g} : ℝ) * fill q W₀ D g k).det
      = (s + D) * ((K q W₀ s).submatrix Fin.succ Fin.succ).det := by
    rw [← Matrix.det_transpose, Dets.bordered _ (fun _ => 0)]
    · congr 1
      · simp [c0]
      · congr 1
        ext g k
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, K, c1]
        have hq' : (q g.succ : ℝ) ≠ 0 := by exact_mod_cast (hq g.succ).ne'
        by_cases e : g = k
        · subst e; simp only [if_true, fill]; field_simp; ring
        · have e' : g.succ ≠ k.succ := fun h => e (Fin.succ_injective _ h)
          rw [if_neg (Ne.symm e'), if_neg e', fill, if_neg (Ne.symm e'), Net.M, hsym g.succ]
          ring
    · intro i
      simp only [mul_zero, Finset.sum_const_zero, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, c0, Nat.cast_zero, zero_mul]
      rw [if_neg (Fin.succ_ne_zero i).symm, sub_zero]
  rw [key] at h
  apply mul_right_cancel₀ hs
  rw [mul_assoc, ← pow_succ, h]
  ring

/-- Two monic polynomials that agree up to a constant on all large negative numbers. -/
theorem poly_eq {p r : ℝ[X]} (hp : p.Monic) (hr : r.Monic) {a b : ℝ} (ha : a ≠ 0)
    (h : ∀ s : ℝ, 0 < s → a * p.eval (-s) = b * r.eval (-s)) : p = r := by
  have e : C a * p = C b * r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.Iio 0)
    · intro x hx
      have := h (-x) (neg_pos.2 hx)
      simpa using this
    · exact Set.Iio_infinite 0
  have l := congrArg Polynomial.leadingCoeff e
  rw [leadingCoeff_mul, leadingCoeff_mul, hp, hr, leadingCoeff_C, leadingCoeff_C, mul_one,
    mul_one] at l
  subst l
  exact mul_left_cancel₀ (by simpa using ha) e

end BlowupThresholds.Hub
