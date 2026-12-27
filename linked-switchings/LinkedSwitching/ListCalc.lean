module

public import LinkedSwitching.Twist
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-! # Calculations with integer lists that the kernel can carry out -/

namespace LinkedSwitching

open Polynomial

/-- Entry `j` of row `i`. -/
def ent (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

/-- Scalar product of two lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

theorem dot_eq (n : ℕ) : ∀ l m : List ℤ, l.length ≤ n →
    dot l m = ∑ j : Fin n, l.getD j 0 * m.getD j 0 := by
  induction n with
  | zero =>
    intro l m h
    have : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    subst this; simp [dot]
  | succ n ih =>
    intro l m h
    rcases l with _ | ⟨a, l⟩
    · simp [dot]
    rcases m with _ | ⟨b, m⟩
    · simp [dot]
    rw [dot, ih l m (by simpa using h), Fin.sum_univ_succ]
    simp

/-- The polynomial with the listed coefficients, constant term first. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * toPoly l

/-- Sum of coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: padd l m

/-- Product of coefficient lists. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => padd (m.map (a * ·)) (0 :: pmul l m)

theorem toPoly_padd : ∀ l m : List ℤ, toPoly (padd l m) = toPoly l + toPoly m
  | [], m => by simp [padd, toPoly]
  | a :: l, [] => by simp [padd, toPoly]
  | a :: l, b :: m => by
    rw [padd, toPoly, toPoly_padd l m, toPoly, toPoly, C_add]; ring

theorem toPoly_smul (a : ℤ) : ∀ m : List ℤ, toPoly (m.map (a * ·)) = C a * toPoly m
  | [] => by simp [toPoly]
  | b :: m => by rw [List.map_cons, toPoly, toPoly_smul a m, toPoly, C_mul]; ring

theorem toPoly_pmul : ∀ l m : List ℤ, toPoly (pmul l m) = toPoly l * toPoly m
  | [], m => by simp [pmul, toPoly]
  | a :: l, m => by
    rw [pmul, toPoly_padd, toPoly_smul, toPoly, toPoly_pmul l m, toPoly, C_0]; ring

/-- All entries are divisible by `n`. -/
def zeroMod (n : ℤ) (l : List ℤ) : Bool := l.all fun a => a % n == 0

/-- `l` and `m` agree modulo `n`. -/
def eqMod (n : ℤ) (l m : List ℤ) : Bool := zeroMod n (padd l (m.map (-1 * ·)))

/-- Reduction modulo `n`. -/
noncomputable def red (n : ℕ) (l : List ℤ) : (ZMod n)[X] :=
  (toPoly l).map (Int.castRingHom (ZMod n))

theorem red_cons (n : ℕ) (a : ℤ) (l : List ℤ) : red n (a :: l) = C (a : ZMod n) + X * red n l := by
  simp [red, toPoly]

theorem red_eq_zero (n : ℕ) : ∀ l : List ℤ, zeroMod n l = true → red n l = 0
  | [], _ => by simp [red, toPoly]
  | a :: l, h => by
    simp only [zeroMod, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have h1 : (a : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mpr
      (Int.dvd_of_emod_eq_zero h.1)
    rw [red_cons, red_eq_zero n l h.2, h1]; simp

theorem red_pmul (n : ℕ) (l m : List ℤ) : red n (pmul l m) = red n l * red n m := by
  rw [red, toPoly_pmul, Polynomial.map_mul]; rfl

theorem red_padd (n : ℕ) (l m : List ℤ) : red n (padd l m) = red n l + red n m := by
  rw [red, toPoly_padd, Polynomial.map_add]; rfl

theorem red_eq (n : ℕ) {l m : List ℤ} (h : eqMod n l m = true) : red n l = red n m := by
  have := red_eq_zero n _ h
  rw [red_padd, red, red, toPoly_smul, Polynomial.map_mul] at this
  rw [← sub_eq_zero, ← this]
  simp [red, sub_eq_add_neg]

theorem toPoly_monic : ∀ l : List ℤ, l.getLast? = some 1 →
    (toPoly l).Monic ∧ (toPoly l).natDegree + 1 = l.length
  | [], h => by simp at h
  | [a], h => by
    have : a = 1 := by simpa using h
    subst this; simp [toPoly]
  | a :: b :: l, h => by
    obtain ⟨hm, hd⟩ := toPoly_monic (b :: l) (by simpa [List.getLast?_cons_cons] using h)
    have hX : (X * toPoly (b :: l)).Monic := monic_X.mul hm
    have hdX : (X * toPoly (b :: l)).natDegree = (toPoly (b :: l)).natDegree + 1 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, add_comm]
    have hlt : (C a).degree < (X * toPoly (b :: l)).degree := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree hX.ne_zero, hdX]
      exact_mod_cast Nat.succ_pos _
    rw [toPoly]
    refine ⟨hX.add_of_right hlt, ?_⟩
    rw [natDegree_add_eq_right_of_degree_lt hlt, hdX, hd, List.length_cons (a := a)]

theorem red_monic (n : ℕ) [Nontrivial (ZMod n)] {l : List ℤ} (h : l.getLast? = some 1) :
    (red n l).Monic ∧ (red n l).natDegree + 1 = l.length := by
  obtain ⟨hm, hd⟩ := toPoly_monic l h
  exact ⟨hm.map _, by rw [red, hm.natDegree_map, hd]⟩

/-- Horner evaluation. -/
def hev {K : Type*} [CommRing K] (x : K) : List ℤ → K
  | [] => 0
  | c :: l => c + x * hev x l

theorem eval_red (n : ℕ) (x : ZMod n) : ∀ l : List ℤ, (red n l).eval x = hev x l
  | [] => by simp [red, toPoly, hev]
  | a :: l => by rw [red_cons, hev, ← eval_red n x l]; simp

/-- Real and imaginary part of the value at `t i`. -/
def gev {K : Type*} [CommRing K] (t : K) : List ℤ → K × K
  | [] => (0, 0)
  | c :: l => (c - t * (gev t l).2, t * (gev t l).1)

theorem aeval_gev (n : ℕ) [Fact n.Prime] {i : AlgebraicClosure (ZMod n)} (hi : i * i = -1)
    (t : ZMod n) (e : AlgebraicClosure (ZMod n)) (he : e = 1 ∨ e = -1) : ∀ l : List ℤ,
    aeval (e * (algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) t * i)) (red n l)
      = algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) (gev t l).1
        + e * i * algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) (gev t l).2
  | [] => by simp [red, toPoly, gev]
  | a :: l => by
    have hee : e * e = 1 := by rcases he with h | h <;> simp [h]
    rw [red_cons, map_add, map_mul, aeval_X, aeval_C, aeval_gev n hi t e he l]
    simp only [gev, map_sub, map_mul]
    linear_combination (algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) t *
      algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) (gev t l).2) * (hee * (i * i) + hi)

theorem nonSquareOn_red (n : ℕ) [Fact n.Prime] {i : AlgebraicClosure (ZMod n)} (hi : i * i = -1)
    (S : List (ZMod n)) (l : List ℤ)
    (h : ∀ t ∈ S, ∀ r : ZMod n, (gev t l).1 * (gev t l).1 + (gev t l).2 * (gev t l).2 ≠ r * r) :
    NonSquareOn {t | t ∈ S} i (red n l) := by
  intro t ht
  refine ⟨_, fun ⟨r, hr⟩ => h t ht r hr, ?_⟩
  have h1 := aeval_gev n hi t 1 (Or.inl rfl) l
  have h2 := aeval_gev n hi t (-1) (Or.inr rfl) l
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  rw [h1, h2]
  simp only [map_add, map_mul]
  linear_combination (-(algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) (gev t l).2 *
      algebraMap (ZMod n) (AlgebraicClosure (ZMod n)) (gev t l).2)) * hi

/-- Repeated twisting, starting from an irreducible polynomial with a certificate. -/
theorem irreducible_iterate (n : ℕ) [Fact n.Prime] (S : List (ZMod n)) (l : List ℤ)
    (hl : l.getLast? = some 1) (hirr : Irreducible (red n l)) (h2 : (2 : ZMod n) ∈ S)
    (h0 : ∀ t ∈ S, t ≠ 0) (hS : ∀ t ∈ S, t + t⁻¹ ∈ S)
    (h : ∀ t ∈ S, ∀ r : ZMod n, (gev t l).1 * (gev t l).1 + (gev t l).2 * (gev t l).2 ≠ r * r)
    (k : ℕ) : Irreducible ((twist^[k]) (red n l)) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod n)) (n := 2) (by norm_num)
  rw [pow_two] at hi
  have key : ∀ k : ℕ, ((twist^[k]) (red n l)).Monic ∧ Irreducible ((twist^[k]) (red n l)) ∧
      NonSquareOn {t | t ∈ S} i ((twist^[k]) (red n l)) := by
    intro k
    induction k with
    | zero => exact ⟨(red_monic n hl).1, hirr, nonSquareOn_red n hi S l h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a, b, c⟩ := ih
      exact ⟨(twist_monic_natDegree a).1, irreducible_twist hi h2 a b c, c.twist hi h0 hS⟩
  exact (key k).2.1

theorem twist_iterate_map {R T : Type*} [CommRing R] [Nontrivial R] [CommRing T] [Nontrivial T]
    (φ : R →+* T) {f : R[X]} (hf : f.Monic) (k : ℕ) :
    ((twist^[k]) f).Monic ∧ ((twist^[k]) f).map φ = (twist^[k]) (f.map φ) := by
  induction k with
  | zero => exact ⟨hf, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
    exact ⟨(twist_monic_natDegree ih.1).1, (twist_map ih.1 φ).symm⟩

/-- Irreducibility modulo a prime at every stage gives irreducibility over `ℚ`. -/
theorem irreducible_rat (n : ℕ) [Fact n.Prime] (l : List ℤ) (hl : l.getLast? = some 1) (k : ℕ)
    (h : Irreducible ((twist^[k]) (red n l))) :
    Irreducible ((twist^[k]) ((toPoly l).map (Int.castRingHom ℚ))) := by
  have hm := (toPoly_monic l hl).1
  obtain ⟨h1, h2⟩ := twist_iterate_map (Int.castRingHom (ZMod n)) hm k
  obtain ⟨_, h3⟩ := twist_iterate_map (Int.castRingHom ℚ) hm k
  rw [← h3]
  have h4 : Irreducible ((twist^[k]) (toPoly l)) :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod n)) _ h1 (by rw [h2]; exact h)
  exact (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) h1).mp h4

end LinkedSwitching
