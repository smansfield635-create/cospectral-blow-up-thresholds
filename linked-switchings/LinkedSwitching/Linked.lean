module

public import LinkedSwitching.Criterion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! The general form of a linked switching. -/
namespace LinkedSwitching
open Matrix Polynomial Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem reflection_symm (u : V → ℝ) : (reflection u)ᵀ = reflection u := by
  rw [reflection, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem reflection_mulVec (u x : V → ℝ) : reflection u *ᵥ x = x - (2 / (u ⬝ᵥ u) * (u ⬝ᵥ x)) • u := by
  rw [reflection, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  funext i; simp; ring

theorem reflection_sq (u : V → ℝ) : reflection u * reflection u = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, one_mulVec, reflection_mulVec, reflection_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  by_cases h : u ⬝ᵥ u = 0
  · simp [h]
  · funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring

/-- If `x` runs through an invariant subspace whose vectors are multiples of `u` on the support of `u`, the reflection does
not change the entries `(A ^ m) v v` at the support of `u`. -/
theorem reflected_entry {M : Matrix V V ℝ} (hM : Mᵀ = M) {u : V → ℝ} (K : Submodule ℝ (V → ℝ)) (hu : u ∈ K)
    (hK : ∀ x ∈ K, M *ᵥ x ∈ K) (hm : ∀ x ∈ K, ∃ a : ℝ, ∀ v, u v ≠ 0 → x v = a * u v) {v : V} (hv : u v ≠ 0) (m : ℕ) :
    (Pi.single v 1 - (2 / (u ⬝ᵥ u) * u v) • u) ⬝ᵥ (M ^ m *ᵥ (Pi.single v 1 - (2 / (u ⬝ᵥ u) * u v) • u)) = (M ^ m) v v := by
  have hp : ∀ m : ℕ, M ^ m *ᵥ u ∈ K := by
    intro m
    induction m with
    | zero => simpa using hu
    | succ m ih => rw [pow_succ', ← mulVec_mulVec]; exact hK _ ih
  obtain ⟨a, ha⟩ := hm _ (hp m)
  have s1 : u ⬝ᵥ (M ^ m *ᵥ u) = a * (u ⬝ᵥ u) := by
    simp only [dotProduct, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : u x = 0
    · simp [hx]
    · rw [ha x hx]; ring
  have s2 : u ⬝ᵥ (M ^ m *ᵥ Pi.single v 1) = a * u v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_pow, hM, dotProduct_single, mul_one, ha v hv]
  have s3 : (Pi.single v 1 : V → ℝ) ⬝ᵥ (M ^ m *ᵥ u) = a * u v := by rw [single_dotProduct, one_mul, ha v hv]
  have s4 : (Pi.single v 1 : V → ℝ) ⬝ᵥ (M ^ m *ᵥ Pi.single v 1) = (M ^ m) v v := by simp
  have h0 : u ⬝ᵥ u ≠ 0 := by
    intro h
    have := (sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (u x)).1 h v (mem_univ v)
    exact hv (mul_self_eq_zero.1 this)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    s1, s2, s3, s4]
  field_simp; ring

theorem linked_sameData {A B : Matrix V V ℚ} (hA : Aᵀ = A) {u s : V → ℝ} (hd : ∀ v, u v = 0 ∨ s v = 0)
    (K₁ K₂ : Submodule ℝ (V → ℝ)) (h1 : u ∈ K₁) (h2 : s ∈ K₂)
    (i1 : ∀ x ∈ K₁, A.map ((↑) : ℚ → ℝ) *ᵥ x ∈ K₁) (i2 : ∀ x ∈ K₂, A.map ((↑) : ℚ → ℝ) *ᵥ x ∈ K₂)
    (m1 : ∀ x ∈ K₁, ∃ a : ℝ, ∀ v, u v ≠ 0 → x v = a * u v) (m2 : ∀ x ∈ K₂, ∃ a : ℝ, ∀ v, s v ≠ 0 → x v = a * s v)
    (hB : B.map ((↑) : ℚ → ℝ) = (reflection u * reflection s)ᵀ * A.map ((↑) : ℚ → ℝ) * (reflection u * reflection s)) :
    SameData A B := by
  set M := A.map ((↑) : ℚ → ℝ) with hMd
  set R := reflection u * reflection s with hR
  have hM : Mᵀ = M := by rw [hMd, ← transpose_map, hA]
  have o1 : Rᵀ * R = 1 := by
    rw [hR, transpose_mul, reflection_symm, reflection_symm, mul_assoc, ← mul_assoc (reflection u), reflection_sq,
      one_mul, reflection_sq]
  have o2 : R * Rᵀ = 1 := mul_eq_one_comm.1 o1
  have us : u ⬝ᵥ s = 0 := sum_eq_zero fun v _ => by rcases hd v with e | e <;> simp [e]
  let c : ℚ →+* ℝ := Rat.castHom ℝ
  have hch : A.charpoly = B.charpoly := by
    apply Polynomial.map_injective c c.injective
    rw [← charpoly_map, ← charpoly_map]
    show M.charpoly = (B.map ((↑) : ℚ → ℝ)).charpoly
    rw [hB, Matrix.charpoly_mul_comm, ← mul_assoc, o2, one_mul]
  have hpow : ∀ m : ℕ, (B.map ((↑) : ℚ → ℝ)) ^ m = Rᵀ * M ^ m * R := by
    intro m
    induction m with
    | zero => simp [o1]
    | succ m ih =>
      rw [pow_succ, ih, hB, pow_succ]
      calc Rᵀ * M ^ m * R * (Rᵀ * M * R) = Rᵀ * M ^ m * (R * Rᵀ) * M * R := by simp only [mul_assoc]
        _ = _ := by rw [o2, mul_one]; simp only [mul_assoc]
  refine ⟨hch, fun v => ?_⟩
  rw [charpoly_deleteVertex, charpoly_deleteVertex]
  refine adjugate_charmatrix_eq hch v fun m => c.injective ?_
  have cp : ∀ (N : Matrix V V ℚ), c ((N ^ m) v v) = ((N.map ((↑) : ℚ → ℝ)) ^ m) v v := fun N =>
    congrFun (congrFun (map_pow (RingHom.mapMatrix (m := V) c) N m) v) v
  rw [cp, cp, hpow]
  have e1 : (Rᵀ * M ^ m * R) v v = (R *ᵥ Pi.single v 1) ⬝ᵥ (M ^ m *ᵥ (R *ᵥ Pi.single v 1)) := by
    have : (Rᵀ * M ^ m * R) v v = (Pi.single v 1 : V → ℝ) ⬝ᵥ ((Rᵀ * M ^ m * R) *ᵥ Pi.single v 1) := by simp
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e1, hR, ← mulVec_mulVec, reflection_mulVec s, reflection_mulVec u, dotProduct_sub, dotProduct_smul, us, smul_zero, sub_zero,
    dotProduct_single, dotProduct_single, mul_one, mul_one]
  by_cases hu : u v = 0
  · by_cases hs : s v = 0
    · simp [hu, hs, hMd]
    · have := reflected_entry hM K₂ h2 i2 m2 hs m
      rw [hu, mul_zero, zero_smul, sub_zero, this]
  · have hs : s v = 0 := (hd v).resolve_left hu
    have := reflected_entry hM K₁ h1 i1 m1 hu m
    rw [hs, mul_zero, zero_smul, sub_zero, this]
end LinkedSwitching
