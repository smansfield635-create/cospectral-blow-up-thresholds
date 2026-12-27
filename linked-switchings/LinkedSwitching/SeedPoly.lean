module

public import LinkedSwitching.ListCalc
public import LinkedSwitching.Data
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! # The three factors of the seed stay irreducible under repeated twisting -/

namespace LinkedSwitching

open Polynomial

instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem irreducible_cubic (n : ℕ) [Fact n.Prime] (l : List ℤ) (hl : l.getLast? = some 1)
    (h3 : l.length = 4) (h : ∀ x : ZMod n, hev x l ≠ 0) : Irreducible (red n l) := by
  obtain ⟨hm, hd⟩ := red_monic n hl
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => h x ?_
  rw [← eval_red]
  exact (mem_roots'.mp hx).2

theorem irr1 (k : ℕ) : Irreducible ((twist^[k]) ((toPoly Data.f1).map (Int.castRingHom ℚ))) := by
  refine irreducible_rat 19 _ (by decide) k (irreducible_iterate 19 [2, 12, 1] _ (by decide)
    (irreducible_cubic 19 _ (by decide) (by decide) (by decide +kernel)) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) k)

theorem irr2 (k : ℕ) : Irreducible ((twist^[k]) ((toPoly Data.f2).map (Int.castRingHom ℚ))) := by
  refine irreducible_rat 11 _ (by decide) k (irreducible_iterate 11 [2, 8, 4, 7] _ (by decide)
    (irreducible_cubic 11 _ (by decide) (by decide) (by decide +kernel)) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) k)

/-- Row `m` of the table of cubes. -/
def row (L : List (List ℤ)) (m : ℕ) : List ℤ := L.getD m []

theorem chain_ok : ∀ m : Fin 35,
    eqMod 3 (pmul (pmul (row Data.chain m) (row Data.chain m)) (row Data.chain m))
      (padd (pmul (row Data.quot m) Data.f3) (row Data.chain (m + 1))) = true := by
  decide +kernel

theorem chain_dvd : ∀ m : ℕ, m ≤ 35 →
    red 3 Data.f3 ∣ X ^ 3 ^ m - red 3 (row Data.chain m) := by
  intro m
  induction m with
  | zero =>
    intro _
    have : red 3 (row Data.chain 0) = X := by
      rw [show row Data.chain 0 = [0, 1] by decide +kernel]
      simp [red, toPoly]
    rw [this]; simp
  | succ m ih =>
    intro hm
    obtain ⟨q, hq⟩ := ih (by omega)
    have e := red_eq 3 (chain_ok ⟨m, by omega⟩)
    simp only [red_pmul, red_padd] at e
    have e1 : (X : (ZMod 3)[X]) ^ 3 ^ m = red 3 (row Data.chain m) + red 3 Data.f3 * q := by
      rw [← hq]; ring
    rw [pow_succ, pow_mul, e1]
    refine ⟨red 3 (row Data.quot m) + q * (3 * red 3 (row Data.chain m) ^ 2
      + 3 * red 3 (row Data.chain m) * (red 3 Data.f3 * q) + (red 3 Data.f3 * q) ^ 2), ?_⟩
    linear_combination e

theorem coprime_of_bezout (m : ℕ) (hm : m ≤ 35) (s t : List ℤ)
    (h : eqMod 3 (padd (pmul s (padd (row Data.chain m) [0, -1])) (pmul t Data.f3)) [1] = true) :
    IsCoprime (red 3 Data.f3) (X ^ 3 ^ m - X) := by
  obtain ⟨q, hq⟩ := chain_dvd m hm
  have e := red_eq 3 h
  simp only [red_pmul, red_padd] at e
  have h1 : red 3 [0, -1] = -X := by simp [red, toPoly]
  have h2 : red 3 [1] = 1 := by simp [red, toPoly]
  rw [h1, h2] at e
  refine ⟨red 3 t - red 3 s * q, red 3 s, ?_⟩
  linear_combination e + red 3 s * hq

theorem irreducible_f3 : Irreducible (red 3 Data.f3) := by
  obtain ⟨_, hd⟩ := red_monic 3 (l := Data.f3) (by decide +kernel)
  have hd : (red 3 Data.f3).natDegree = 35 := by
    have : Data.f3.length = 36 := by decide +kernel
    omega
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime', hd, Nat.card_zmod]
  refine ⟨by norm_num, ?_, ?_⟩
  · have h := chain_dvd 35 le_rfl
    have e : red 3 (row Data.chain 35) = X := by
      rw [show row Data.chain 35 = [0, 1] by decide +kernel]
      simp [red, toPoly]
    rwa [e] at h
  · intro p hp hdvd
    have : p = 5 ∨ p = 7 := by
      rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 5 * 7 from hdvd) with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
    rcases this with rfl | rfl
    · exact coprime_of_bezout 7 (by norm_num) Data.s7 Data.t7 (by decide +kernel)
    · exact coprime_of_bezout 5 (by norm_num) Data.s5 Data.t5 (by decide +kernel)

theorem irr3 (k : ℕ) : Irreducible ((twist^[k]) ((toPoly Data.f3).map (Int.castRingHom ℚ))) := by
  refine irreducible_rat 3 _ (by decide +kernel) k (irreducible_iterate 3 [2, 1] _
    (by decide +kernel) irreducible_f3 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) k)

end LinkedSwitching
