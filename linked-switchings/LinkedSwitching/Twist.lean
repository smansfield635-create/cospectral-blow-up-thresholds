module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-!
# The substitution `f ↦ x ^ d * f (x - 1 / x)`

Attaching a leaf to every vertex of a graph changes the characteristic polynomial in this way.
We show that irreducibility over a finite field persists under iteration, given a certificate on
the orbit of `2` under `t ↦ t + 1 / t`.
-/

namespace LinkedSwitching

open Polynomial

section Ring

variable {R : Type*} [CommRing R]

/-- `twist f = x ^ d * f (x - 1 / x)`, where `d` is the degree of `f`. -/
noncomputable def twist (f : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), C (f.coeff k) * (X ^ 2 - 1) ^ k * X ^ (f.natDegree - k)

theorem aeval_twist {S : Type*} [Ring S] [Algebra R S] (f : R[X]) (c a : S) (hc : Commute a c)
    (h : c * c = a * c + 1) : aeval c (twist f) = c ^ f.natDegree * aeval a f := by
  rw [aeval_eq_sum_range (p := f), twist, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : c ^ 2 - 1 = a * c := by rw [pow_two, h]; abel
  simp only [map_mul, aeval_C, map_pow, map_sub, aeval_X, map_one, h1, hc.mul_pow]
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk', ← Algebra.smul_def,
    mul_smul_comm, (hc.pow_pow k f.natDegree).eq]

theorem twist_monic_natDegree [Nontrivial R] {f : R[X]} (hf : f.Monic) :
    (twist f).Monic ∧ (twist f).natDegree = 2 * f.natDegree := by
  have hq : (X ^ 2 - 1 : R[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : R) (two_ne_zero)
  have hqd : (X ^ 2 - 1 : R[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (R := R) (n := 2) (a := 1)
  set d := f.natDegree with hd
  have hm : ((X ^ 2 - 1 : R[X]) ^ d).Monic := hq.pow d
  have hmd : ((X ^ 2 - 1 : R[X]) ^ d).natDegree = 2 * d := by
    rw [hq.natDegree_pow, hqd, mul_comm]
  have e : twist f = (∑ k ∈ Finset.range d, C (f.coeff k) * (X ^ 2 - 1) ^ k * X ^ (d - k))
      + (X ^ 2 - 1) ^ d := by
    rw [twist, ← hd, Finset.sum_range_succ]
    have : f.coeff d = 1 := hf
    simp [this]
  have hlt : (∑ k ∈ Finset.range d, C (f.coeff k) * (X ^ 2 - 1 : R[X]) ^ k * X ^ (d - k)).degree
      < ((X ^ 2 - 1 : R[X]) ^ d).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hmd]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    have hk := Finset.mem_range.mp hk
    refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    refine lt_of_le_of_lt natDegree_mul_le ?_
    refine lt_of_le_of_lt (add_le_add (natDegree_C_mul_le _ _) (natDegree_X_pow_le _)) ?_
    rw [hq.natDegree_pow, hqd]
    have : k * 2 + (d - k) < 2 * d := by omega
    exact this
  rw [e]
  exact ⟨hm.add_of_right hlt, by rw [natDegree_add_eq_right_of_degree_lt hlt, hmd]⟩

theorem twist_map {S : Type*} [CommRing S] [Nontrivial S] {f : R[X]} (hf : f.Monic) (φ : R →+* S) :
    twist (f.map φ) = (twist f).map φ := by
  simp only [twist, hf.natDegree_map, Polynomial.map_sum, Polynomial.map_mul, map_C, coeff_map,
    Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one]

theorem eval_zero_twist {f : R[X]} (hf : f.Monic) :
    (twist f).eval 0 = (-1) ^ f.natDegree := by
  rw [twist, Finset.sum_range_succ]
  have h1 : f.coeff f.natDegree = 1 := hf
  rw [eval_add, eval_finsetSum, Finset.sum_eq_zero, zero_add]
  · simp [h1]
  · intro k hk
    have : f.natDegree - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    simp [this]

end Ring

section Finite

variable {K : Type*} [Field K]

/-- The certificate: along a set `S` of nonzero elements closed under `t ↦ t + 1 / t`, the value
`f (t i) * f (-t i)`, where `i ^ 2 = -1`, is an element of `K` that is not a square in `K`. -/
def NonSquareOn (S : Set K) (i : AlgebraicClosure K) (f : K[X]) : Prop :=
  ∀ t ∈ S, ∃ c : K, ¬ IsSquare c ∧
    aeval (algebraMap K (AlgebraicClosure K) t * i) f *
      aeval (-(algebraMap K (AlgebraicClosure K) t * i)) f = algebraMap K _ c

theorem NonSquareOn.twist {S : Set K} {i : AlgebraicClosure K} (hi : i * i = -1)
    (hS0 : ∀ t ∈ S, t ≠ 0) (hS : ∀ t ∈ S, t + t⁻¹ ∈ S) {f : K[X]} (h : NonSquareOn S i f) :
    NonSquareOn S i (twist f) := by
  intro t ht
  obtain ⟨c, hc, e⟩ := h _ (hS t ht)
  have ht0 := hS0 t ht
  set a := algebraMap K (AlgebraicClosure K)
  have hat : a t ≠ 0 := by simpa [a] using ht0
  have key : (a t * i) * (a t * i) = (a (t + t⁻¹) * i) * (a t * i) + 1 := by
    have : a (t + t⁻¹) = a t + (a t)⁻¹ := by simp [a]
    rw [this]
    have h2 : (a t)⁻¹ * a t = 1 := inv_mul_cancel₀ hat
    linear_combination (-(a t)⁻¹ * a t) * hi + h2
  have key' : (-(a t * i)) * (-(a t * i)) = (-(a (t + t⁻¹) * i)) * (-(a t * i)) + 1 := by
    linear_combination key
  refine ⟨(t ^ f.natDegree) * (t ^ f.natDegree) * c, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hc
    refine ⟨r * (t ^ f.natDegree)⁻¹, ?_⟩
    have h3 : t ^ f.natDegree ≠ 0 := pow_ne_zero _ ht0
    field_simp
    linear_combination hr
  · rw [aeval_twist f _ _ (Commute.all _ _) key, aeval_twist f _ _ (Commute.all _ _) key']
    have h4 : (a t * i) ^ f.natDegree * (-(a t * i)) ^ f.natDegree
        = a ((t ^ f.natDegree) * (t ^ f.natDegree)) := by
      rw [← mul_pow, map_mul, map_pow, ← mul_pow]
      congr 1
      linear_combination (-(a t) * a t) * hi
    rw [map_mul, ← h4, ← e]
    ring

/-- If `f` is irreducible with root `α` and `α ^ 2 + 4` has non-square norm, then `twist f` is
irreducible. The hypothesis is the certificate at `t = 2`. -/
theorem irreducible_twist [Finite K] {S : Set K} {i : AlgebraicClosure K} (hi : i * i = -1) (h2 : (2 : K) ∈ S)
    {f : K[X]} (hf : f.Monic) (hirr : Irreducible f) (h : NonSquareOn S i f) :
    Irreducible (twist f) := by
  classical
  obtain ⟨hTm, hTd⟩ := twist_monic_natDegree hf
  have hd : 0 < f.natDegree := hirr.natDegree_pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (twist f)
    (by rw [degree_eq_natDegree hTm.ne_zero, hTd]; exact_mod_cast (by omega : 2 * f.natDegree ≠ 0))
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h3 : aeval (0 : AlgebraicClosure K) (twist f)
        = algebraMap K (AlgebraicClosure K) ((twist f).eval 0) := by
      have := aeval_algebraMap_apply (AlgebraicClosure K) (0 : K) (twist f)
      rwa [map_zero, coe_aeval_eq_eval] at this
    rw [h3, eval_zero_twist hf] at hβ
    simp at hβ
  obtain ⟨α, hα⟩ : ∃ α, α = β - β⁻¹ := ⟨_, rfl⟩
  have hfα : aeval α f = 0 := by
    have h4 := aeval_twist f β α (Commute.all _ _) (by rw [hα]; field_simp; ring)
    rw [hβ] at h4
    exact (mul_eq_zero.mp h4.symm).resolve_left (pow_ne_zero _ hβ0)
  have hmα : minpoly K α = f := (minpoly.eq_of_irreducible_of_monic hirr hfα hf).symm
  have hiα : IsIntegral K α := ⟨f, hf, hfα⟩
  have hiβ : IsIntegral K β := ⟨twist f, hTm, hβ⟩
  have hnot : β ∉ IntermediateField.adjoin K {α} := by
    intro hmem
    have : FiniteDimensional K (IntermediateField.adjoin K {α}) :=
      IntermediateField.adjoin.finiteDimensional hiα
    obtain ⟨a', ha'⟩ : ∃ a' : IntermediateField.adjoin K {α},
      a' = IntermediateField.AdjoinSimple.gen K α := ⟨_, rfl⟩
    have ha : (a' : AlgebraicClosure K) = α := by
      rw [ha']; exact IntermediateField.AdjoinSimple.coe_gen K α
    obtain ⟨b', hb⟩ : ∃ b' : IntermediateField.adjoin K {α}, (b' : AlgebraicClosure K) = β :=
      ⟨⟨β, hmem⟩, rfl⟩
    have hsq : a' ^ 2 + 4 = (2 * b' - a') ^ 2 := by
      apply Subtype.ext
      have h5 : ((a' ^ 2 + 4 : IntermediateField.adjoin K {α}) : AlgebraicClosure K)
          = α ^ 2 + 4 := by
        change (a' : AlgebraicClosure K) ^ 2 + 4 = _; rw [ha]
      have h6 : (((2 * b' - a') ^ 2 : IntermediateField.adjoin K {α}) : AlgebraicClosure K)
          = (2 * β - α) ^ 2 := by
        change (2 * (b' : AlgebraicClosure K) - (a' : AlgebraicClosure K)) ^ 2 = _; rw [ha, hb]
      rw [h5, h6, hα]
      field_simp
      ring
    obtain ⟨c, hc, e⟩ := h 2 h2
    apply hc
    refine ⟨Algebra.norm K (2 * b' - a'), ?_⟩
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [← pow_two, ← map_pow (Algebra.norm K), ← hsq, ← e,
      Algebra.norm_eq_prod_embeddings K (AlgebraicClosure K)]
    have hval : ∀ y : AlgebraicClosure K,
        aeval y f = ∏ σ : IntermediateField.adjoin K {α} →ₐ[K] AlgebraicClosure K, (y - σ a') := by
      intro y
      have hsp : (f.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
      have hsep : (f.map (algebraMap K (AlgebraicClosure K))).Separable :=
        (PerfectField.separable_of_irreducible hirr).map
      have h7 : aeval y f = ∏ r ∈ (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset,
          (y - r) := by
        rw [← eval_map_algebraMap]
        conv_lhs => rw [hsp.eq_prod_roots_of_monic (hf.map _)]
        rw [eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod,
          Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
        simp
      have hgen : (IntermediateField.adjoin.powerBasis hiα).gen = a' := by
        rw [ha']; exact IntermediateField.adjoin.powerBasis_gen hiα
      have hmin : minpoly K (IntermediateField.adjoin.powerBasis hiα).gen = f := by
        rw [hgen, ← hmα, ha']; exact IntermediateField.minpoly_gen K α
      rw [h7, Finset.prod_subtype (p := fun x => x ∈ (minpoly K
        (IntermediateField.adjoin.powerBasis hiα).gen).aroots (AlgebraicClosure K)) _
        (by intro x; rw [Multiset.mem_toFinset, hmin])]
      refine (Fintype.prod_equiv (IntermediateField.adjoin.powerBasis hiα).liftEquiv' _ _ ?_).symm
      intro σ
      rw [PowerBasis.liftEquiv'_apply_coe, hgen]
    rw [hval, hval, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have h8 : algebraMap K (AlgebraicClosure K) 2 = 2 := map_ofNat _ 2
    rw [h8, map_add, map_pow, map_ofNat]
    linear_combination (-4) * hi
  -- degrees
  have hle : IntermediateField.adjoin K {α} ≤ IntermediateField.adjoin K {β} := by
    rw [IntermediateField.adjoin_simple_le_iff, hα]
    have := IntermediateField.mem_adjoin_simple_self K β
    exact sub_mem this (inv_mem this)
  have : FiniteDimensional K (IntermediateField.adjoin K {β}) :=
    IntermediateField.adjoin.finiteDimensional hiβ
  have hfa : Module.finrank K (IntermediateField.adjoin K {α}) = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hiα, hmα]
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle
  have hne : Module.finrank K (IntermediateField.adjoin K {α})
      ≠ Module.finrank K (IntermediateField.adjoin K {β}) := by
    intro h9
    apply hnot
    rw [IntermediateField.eq_of_le_of_finrank_eq hle h9]
    exact IntermediateField.mem_adjoin_simple_self K β
  have hfb := IntermediateField.adjoin.finrank hiβ
  have hpos : 0 < Module.finrank K (IntermediateField.adjoin K {β}) := Module.finrank_pos
  obtain ⟨m, hm⟩ := hdvd
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · simp [hm] at hpos
    · exact absurd (by rw [hm]; ring) hne
    · omega
  have hdeg : 2 * f.natDegree ≤ (minpoly K β).natDegree := by
    rw [← hfb, hm, hfa, mul_comm]
    exact Nat.mul_le_mul_left _ hm2
  have heq : twist f = minpoly K β := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hiβ) hTm
      (minpoly.dvd K β hβ) ?_)
    rw [hTd]; exact hdeg
  rw [heq]
  exact minpoly.irreducible hiβ

end Finite

end LinkedSwitching
