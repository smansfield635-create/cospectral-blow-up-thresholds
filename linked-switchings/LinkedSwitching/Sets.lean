module

public import LinkedSwitching.Classes

@[expose] public section

/-!
# Single switchings for a set of factors

The projection for a set `S` of factors is the sum of the projections, and it belongs to the product of the factors in `S`.
A switching for `S` is also a switching for the complement of `S`.
-/

open Matrix Polynomial Finset

namespace LinkedSwitching

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
variable {A B : Matrix V V ℚ} {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ}

theorem IsSpectralProjection.kill {g : ℚ[X]} {P : Matrix V V ℚ} (h : IsSpectralProjection A g P) : aeval A g * P = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, (h.2.2 _).1 (by rw [mulVec_mulVec, h.2.1]), zero_mulVec]

/-- The projection for a set of factors. -/
theorem HasFactors.proj_set (hA : Aᵀ = A) (h : HasFactors A f E) (S : Finset ι) :
    IsSpectralProjection A (∏ k ∈ S, f k) (∑ k ∈ S, E k) := by
  classical
  obtain ⟨s1, s2, -⟩ := h.facts hA
  have id : ∀ k, E k * E k = E k := fun k => (h.2.2.2 k).2.1
  have hk : ∀ k, aeval A (f k) * E k = 0 := fun k => (h.2.2.2 k).kill
  refine ⟨?_, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [transpose_sum]; exact sum_congr rfl fun k _ => (h.2.2.2 k).1
  · rw [sum_mul]
    refine sum_congr rfl fun k hkS => ?_
    rw [mul_sum, sum_eq_single k (fun j _ hj => s2 k j (Ne.symm hj)) (fun hn => absurd hkS hn), id]
  · rw [← hx, mulVec_mulVec, mul_sum, sum_eq_zero, zero_mulVec]
    intro k hkS
    rw [← mul_prod_erase S f hkS, mul_comm, map_mul, mul_assoc, hk, mul_zero]
  · have h0 : ∀ k, k ∉ S → E k *ᵥ x = 0 := by
      intro k hkS
      have hc : IsCoprime (f k) (∏ j ∈ S, f j) := by
        refine IsCoprime.prod_right fun j hj => ?_
        refine (h.1 k).2.coprime_iff_not_dvd.2 fun hd => hkS ?_
        have := h.2.1 (eq_of_monic_of_associated (h.1 k).1 (h.1 j).1 ((h.1 k).2.associated_of_dvd (h.1 j).2 hd))
        exact this ▸ hj
      obtain ⟨a, b, hab⟩ := hc
      have hcomm : Commute (aeval A (∏ j ∈ S, f j)) (E k) := by
        have hAk := (h.facts hA).2.2 k
        rw [aeval_eq_sum_range]
        exact Commute.sum_left _ _ _ fun n _ => (hAk.pow_left n).smul_left _
      have e := congrArg (fun p => aeval A p *ᵥ (E k *ᵥ x)) hab
      simp only [map_add, map_mul, map_one, add_mulVec, one_mulVec] at e
      rw [← mulVec_mulVec, mulVec_mulVec _ (aeval A (f k)), hk, zero_mulVec, mulVec_zero, zero_add, ← mulVec_mulVec,
        mulVec_mulVec _ (aeval A (∏ j ∈ S, f j)), hcomm.eq, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero] at e
      exact e.symm
    have e := congrArg (fun M => M *ᵥ x) s1
    simp only [one_mulVec, sum_mulVec] at e
    rw [sum_mulVec, ← sum_subset (subset_univ S) fun k _ hkS => h0 k hkS] at *
    exact e

/-- A monic divisor of the product of the factors is the product over a set of factors. -/
theorem monic_dvd_prod (hm : ∀ k, (f k).Monic ∧ Irreducible (f k)) (T : Finset ι) :
    ∀ g : ℚ[X], g.Monic → g ∣ ∏ k ∈ T, f k → ∃ S : Finset ι, g = ∏ k ∈ S, f k := by
  classical
  suffices H : ∀ g : ℚ[X], g.Monic → g ∣ ∏ k ∈ T, f k → ∃ S ⊆ T, g = ∏ k ∈ S, f k by
    intro g h1 h2; obtain ⟨S, -, h⟩ := H g h1 h2; exact ⟨S, h⟩
  induction T using Finset.induction_on with
  | empty =>
    intro g h1 h2
    exact ⟨∅, subset_rfl, by simpa using h1.eq_one_of_isUnit (isUnit_of_dvd_one (by simpa using h2))⟩
  | insert a T ha ih =>
    intro g h1 h2
    rw [prod_insert ha] at h2
    by_cases hd : f a ∣ g
    · obtain ⟨g', rfl⟩ := hd
      have hg' : g'.Monic := (hm a).1.of_mul_monic_left h1
      obtain ⟨S, hS, e⟩ := ih g' hg' ((mul_dvd_mul_iff_left (hm a).1.ne_zero).1 h2)
      exact ⟨insert a S, insert_subset_insert a hS, by rw [prod_insert fun h => ha (hS h), e]⟩
    · obtain ⟨S, hS, e⟩ := ih g h1 (((hm a).2.coprime_iff_not_dvd.2 hd).symm.dvd_of_dvd_mul_left h2)
      exact ⟨S, hS.trans (subset_insert a T), e⟩

/-- Replacing the projection by its complement gives the same switchings. -/
theorem SingleSwitching.compl {g g' : ℚ[X]} {P : Matrix V V ℚ} (hP : IsSpectralProjection A g P)
    (hP' : IsSpectralProjection A g' (1 - P)) (h : SingleSwitching A g B) : SingleSwitching A g' B := by
  classical
  obtain ⟨E', W, d, hE, hd, hin, hout⟩ := h
  obtain rfl := hP.unique hE
  refine ⟨1 - P, W, fun i => if W i then -d i else d i, hP', fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · dsimp only; split_ifs <;> rcases hd i with e | e <;> simp [e]
  · rw [← hin i j hij]
    by_cases h1 : W i <;> by_cases h2 : W j <;> simp_all
  · obtain ⟨h0, h1⟩ := hout i j hij
    have hne : i ≠ j := by rintro rfl; exact hij Iff.rfl
    refine ⟨by rw [Matrix.sub_apply, h0, Matrix.one_apply_ne hne, sub_zero], ?_⟩
    have e : (A - 2 • (A * (1 - P)) : Matrix V V ℚ) i j = -((A - 2 • (A * P) : Matrix V V ℚ) i j) := by
      have e0 : A * (1 - P) = A - A * P := by rw [mul_sub, mul_one]
      rw [e0]
      simp only [two_smul, Matrix.sub_apply, Matrix.add_apply]
      ring
    rw [e, ← h1]
    by_cases h1 : W i <;> by_cases h2 : W j <;> simp_all

/-- A switching with the projection `0` changes nothing. -/
theorem SingleSwitching.eq_of_zero {g : ℚ[X]} (hP : IsSpectralProjection A g 0)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (h : SingleSwitching A g B) : B = A := by
  obtain ⟨E', W, d, hE, hd, hin, hout⟩ := h
  obtain rfl := hP.unique hE
  have key : ∀ i j, d i * d j * B i j = A i j := by
    intro i j
    by_cases hij : W i ↔ W j
    · exact hin i j hij
    · simpa using (hout i j hij).2
  ext i j
  have := key i j
  rcases hd i with a | a <;> rcases hd j with b | b <;> rcases hB i j with c | c <;> rcases hA i j with e | e <;>
    rw [a, b, c, e] at this <;> rw [c, e] <;> norm_num at this

/-- A single switching for a set of factors has the same data. -/
theorem single_sameData_set (hA : Aᵀ = A) (hB : Bᵀ = B) (h : HasFactors A f E) (S : Finset ι)
    (hs : SingleSwitching A (∏ k ∈ S, f k) B) : SameData A B := by
  classical
  obtain ⟨E', W, d, hE, hd, hin, hout⟩ := hs
  obtain rfl := hE.unique (h.proj_set hA S)
  rw [criterion_iff hA hB h, signedSum_iff]
  refine ⟨fun k i => d i * if k ∈ S ∧ W i then -1 else 1, fun k i => ?_, fun i j => ?_⟩
  · rcases hd i with e | e <;> dsimp only <;> split_ifs <;> simp [e]
  have key : ∀ M : ι → ℚ, ∑ k, (d i * if k ∈ S ∧ W i then -1 else 1) * (d j * if k ∈ S ∧ W j then -1 else 1) * M k
      = d i * d j * (∑ k, M k - if (W i ↔ W j) then 0 else 2 * ∑ k ∈ S, M k) := by
    intro M
    have e : (if (W i ↔ W j) then 0 else 2 * ∑ k ∈ S, M k) = ∑ k, if k ∈ S then (if (W i ↔ W j) then 0 else 2 * M k) else 0 := by
      rw [sum_ite_mem, univ_inter]
      split_ifs
      · simp
      · rw [mul_sum]
    rw [e, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S <;> by_cases h1 : W i <;> by_cases h2 : W j <;> simp [hk, h1, h2] <;> ring
  obtain ⟨s1, s2⟩ := h.sums hA i j
  have di := sgn_sq (hd i)
  have dj := sgn_sq (hd j)
  have t1 : (∑ k ∈ S, E k) i j = ∑ k ∈ S, E k i j := Matrix.sum_apply _ _ _ _
  have t2 : (A * ∑ k ∈ S, E k) i j = ∑ k ∈ S, (A * E k) i j := by rw [mul_sum]; exact Matrix.sum_apply _ _ _ _
  rw [key fun k => E k i j, key fun k => (A * E k) i j, s1, s2, ← t1, ← t2]
  by_cases hw : W i ↔ W j
  · have b := hin i j hw
    simp only [hw, ite_true, sub_zero]
    constructor
    · by_cases e : i = j
      · subst e; rw [di, one_mul]
      · simp [e]
    · rw [← b]; linear_combination (-(B i j) * (d j * d j)) * di - B i j * dj
  · obtain ⟨b0, b⟩ := hout i j hw
    have e : i ≠ j := by rintro rfl; exact hw Iff.rfl
    simp only [hw, ite_false, b0, Matrix.one_apply, e]
    refine ⟨by simp, ?_⟩
    have b' : d i * d j * B i j = A i j - 2 * (A * ∑ k ∈ S, E k) i j := by rw [b]; simp [Matrix.sub_apply, two_mul, two_smul]
    rw [← b']; linear_combination (-(B i j) * (d j * d j)) * di - B i j * dj

end LinkedSwitching
