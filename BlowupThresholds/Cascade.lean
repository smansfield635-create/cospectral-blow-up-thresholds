module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Scalar facts behind the chain in paper 2 (Lemmas 4(b) and 10). -/

open Set Real

namespace BlowupThresholds.Cascade

/-- Riccati estimate: if `z' ≥ z² - l z` and `z > 0`, then `e^{-l t}/z(t)` decreases at least
as fast as `(e^{-l t} - 1)/l`. -/
theorem riccati {z z' : ℝ → ℝ} {l T : ℝ} (hl : 0 < l) (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc 0 T, 0 < z t) (hz : ∀ t ∈ Ioo 0 T, z t ^ 2 - l * z t ≤ z' t) :
    exp (-l * T) / z T ≤ 1 / z 0 - (1 - exp (-l * T)) / l := by
  have key : AntitoneOn (fun t => exp (-l * t) / z t + (1 - exp (-l * t)) / l) (Icc 0 T) := by
    have hexp : ∀ t, HasDerivAt (fun t => exp (-l * t)) (exp (-l * t) * (-l)) t := fun t => by
      simpa using ((hasDerivAt_id t).const_mul (-l)).exp
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => (exp (-l * t) * (-l) * z t - exp (-l * t) * z' t) / z t ^ 2
        + (-(exp (-l * t) * (-l))) / l)
    · apply ContinuousOn.add
      · exact ContinuousOn.div (by fun_prop) hc (fun t ht => (hpos t ht).ne')
      · exact fun t _ => (((hexp t).const_sub 1).div_const l).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := (hexp t).div (hd t ht) (hpos t (Ioo_subset_Icc_self ht)).ne'
      have h2 := ((hexp t).const_sub 1).div_const l
      exact (h1.add h2).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hp := hpos t (Ioo_subset_Icc_self ht)
      have he := exp_pos (-l * t)
      have h := hz t ht
      have e : (exp (-l * t) * (-l) * z t - exp (-l * t) * z' t) / z t ^ 2
          + (-(exp (-l * t) * (-l))) / l
          = exp (-l * t) * (z t ^ 2 - l * z t - z' t) / z t ^ 2 := by
        field_simp; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)) (by positivity)
  have := key (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, exp_zero, sub_self, zero_div, add_zero] at this
  linarith

/-- Lemma 4(b): above the level `l` the solution cannot exist for all times. -/
theorem blow_up {z z' : ℝ → ℝ} {l T : ℝ} (hl : 0 < l) (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc 0 T, 0 < z t) (hz : ∀ t ∈ Ioo 0 T, z t ^ 2 - l * z t ≤ z' t) :
    1 - exp (-l * T) < l / z 0 := by
  have h := riccati hl hT hc hd hpos hz
  have h1 : 0 < exp (-l * T) / z T := div_pos (exp_pos _) (hpos T (right_mem_Icc.2 hT))
  have h2 : (1 - exp (-l * T)) / l < 1 / z 0 := by linarith
  rw [div_lt_iff₀ hl] at h2
  calc _ < 1 / z 0 * l := h2
    _ = l / z 0 := by ring

/-- Lemma 10: a stage of size `z 0` passes at least a logarithm on to the next stage `y`. -/
theorem step {z z' y y' : ℝ → ℝ} {l l' d' T : ℝ} (hl : 0 < l) (hl' : 0 ≤ l') (hd' : 0 ≤ d')
    (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc 0 T, 0 < z t) (hz : ∀ t ∈ Ioo 0 T, z t ^ 2 - l * z t ≤ z' t)
    (hyc : ContinuousOn y (Icc 0 T)) (hyd : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy0 : 0 ≤ y 0) (hy : ∀ t ∈ Ioo 0 T, d' * z t - l' * y t ≤ y' t) :
    exp (-l' * T) * (d' * -log (1 - z 0 / l * (1 - exp (-l * T)))) ≤ y T := by
  have hz0 : 0 < z 0 := hpos 0 (left_mem_Icc.2 hT)
  -- the Riccati estimate on every subinterval
  have ric : ∀ t ∈ Icc 0 T, exp (-l * t) / z t ≤ 1 / z 0 - (1 - exp (-l * t)) / l := by
    intro t ht
    have s1 : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have s2 : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    exact riccati hl ht.1 (hc.mono s1) (fun s hs => hd s (s2 hs)) (fun s hs => hpos s (s1 hs))
      (fun s hs => hz s (s2 hs))
  have D : ∀ t ∈ Icc 0 T, 0 < 1 - z 0 / l * (1 - exp (-l * t)) ∧
      z 0 * exp (-l * t) / (1 - z 0 / l * (1 - exp (-l * t))) ≤ z t := by
    intro t ht
    have h := ric t ht
    have hp := hpos t ht
    have he := exp_pos (-l * t)
    have e : 1 - z 0 / l * (1 - exp (-l * t)) = z 0 * (1 / z 0 - (1 - exp (-l * t)) / l) := by
      field_simp
    have q : 0 < exp (-l * t) / z t := div_pos he hp
    have hD : 0 < 1 - z 0 / l * (1 - exp (-l * t)) := by
      rw [e]; exact mul_pos hz0 (q.trans_le h)
    refine ⟨hD, ?_⟩
    rw [div_le_iff₀ hD, e]
    have := mul_le_mul_of_nonneg_left h (mul_pos hp hz0).le
    have e2 : z t * z 0 * (exp (-l * t) / z t) = z 0 * exp (-l * t) := by field_simp
    rw [e2] at this
    linarith
  have hexp : ∀ k t : ℝ, HasDerivAt (fun t => exp (k * t)) (exp (k * t) * k) t := fun k t => by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  have mono : MonotoneOn
      (fun t => exp (l' * t) * y t + d' * log (1 - z 0 / l * (1 - exp (-l * t)))) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => (exp (l' * t) * l' * y t + exp (l' * t) * y' t)
        + d' * (-(z 0 / l * -(exp (-l * t) * -l)) / (1 - z 0 / l * (1 - exp (-l * t)))))
    · apply ContinuousOn.add
      · exact ContinuousOn.mul (by fun_prop) hyc
      · apply ContinuousOn.mul continuousOn_const
        exact ContinuousOn.log (by fun_prop) (fun t ht => (D t ht).1.ne')
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := (hexp l' t).mul (hyd t ht)
      have h2 := ((((hexp (-l) t).const_sub 1).const_mul (z 0 / l)).const_sub 1).log
        (D t (Ioo_subset_Icc_self ht)).1.ne'
      exact (h1.add (h2.const_mul d')).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨hD, hzD⟩ := D t (Ioo_subset_Icc_self ht)
      have h := hy t ht
      have hp := hpos t (Ioo_subset_Icc_self ht)
      have hE : 1 ≤ exp (l' * t) := one_le_exp (mul_nonneg hl' ht.1.le)
      have e : -(z 0 / l * -(exp (-l * t) * -l)) / (1 - z 0 / l * (1 - exp (-l * t)))
          = -(z 0 * exp (-l * t) / (1 - z 0 / l * (1 - exp (-l * t)))) := by
        rw [← neg_div]; congr 1; field_simp
      rw [e]
      have a1 : d' * (z 0 * exp (-l * t) / (1 - z 0 / l * (1 - exp (-l * t)))) ≤ d' * z t :=
        mul_le_mul_of_nonneg_left hzD hd'
      have a2 : d' * z t ≤ exp (l' * t) * (d' * z t) :=
        le_mul_of_one_le_left (mul_nonneg hd' hp.le) hE
      have a3 : exp (l' * t) * (d' * z t) ≤ exp (l' * t) * (l' * y t + y' t) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      nlinarith
  have m := mono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, exp_zero, one_mul, sub_self, sub_zero, log_one, add_zero] at m
  have m' : d' * -log (1 - z 0 / l * (1 - exp (-l * T))) ≤ exp (l' * T) * y T := by linarith
  calc _ ≤ exp (-l' * T) * (exp (l' * T) * y T) := mul_le_mul_of_nonneg_left m' (exp_pos _).le
    _ = y T := by rw [← mul_assoc, ← exp_add]; simp

/-- The logarithm adds more than `b^2/2` at each stage. -/
theorem gain {b : ℝ} (h0 : 0 < b) (h1 : b < 1) : b + b ^ 2 / 2 < -log (1 - b) := by
  have h := hasSum_pow_div_log_of_abs_lt_one (x := b) (by rw [abs_of_pos h0]; exact h1)
  have := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this
  have h3 : 0 < b ^ 3 / 3 := by positivity
  linarith

/-- However small the first size is, finitely many stages carry it above `1`
(the choice of `b_0 < ... < b_l` in Lemma 13). -/
theorem ladder {b₀ : ℝ} (h0 : 0 < b₀) (h1 : b₀ < 1) :
    ∃ (l : ℕ) (b : ℕ → ℝ), b 0 = b₀ ∧ 1 < b l ∧
      ∀ i < l, 0 < b i ∧ b i < 1 ∧ b i < b (i + 1) ∧ b (i + 1) < -log (1 - b i) := by
  have main : ∀ n : ℕ, ∀ a : ℝ, b₀ ≤ a → a < 1 → 1 ≤ a + n * (b₀ ^ 2 / 2) →
      ∃ (l : ℕ) (b : ℕ → ℝ), b 0 = a ∧ 1 < b l ∧
        ∀ i < l, 0 < b i ∧ b i < 1 ∧ b i < b (i + 1) ∧ b (i + 1) < -log (1 - b i) := by
    intro n
    induction n with
    | zero => intro a _ h2 h3; simp at h3; linarith
    | succ n ih =>
      intro a ha h2 h3
      have a0 : 0 < a := h0.trans_le ha
      have g := gain a0 h2
      have sq : b₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h0.le ha 2
      have ap : 0 < a ^ 2 := by positivity
      by_cases hc : a + a ^ 2 / 2 < 1
      · push_cast at h3
        obtain ⟨l, b, e0, e1, e2⟩ := ih (a + a ^ 2 / 2) (by linarith) hc (by nlinarith)
        refine ⟨l + 1, fun i => Nat.casesOn i a b, rfl, e1, ?_⟩
        intro i hi
        cases i with
        | zero =>
          refine ⟨a0, h2, ?_, ?_⟩
          · show a < b 0
            rw [e0]; linarith
          · show b 0 < -log (1 - a)
            rw [e0]; exact g
        | succ i => exact e2 i (by omega)
      · obtain ⟨m, m1, m2⟩ := exists_between g
        refine ⟨1, fun i => Nat.casesOn i a (fun _ => m), rfl, ?_, ?_⟩
        · show 1 < m
          linarith
        · intro i hi
          obtain rfl : i = 0 := by omega
          exact ⟨a0, h2, by show a < m; linarith, m2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b₀ ^ 2 / 2))
  have hp : 0 < b₀ ^ 2 / 2 := by positivity
  rw [div_lt_iff₀ hp] at hn
  exact main n b₀ le_rfl h1 (by linarith)

end BlowupThresholds.Cascade
