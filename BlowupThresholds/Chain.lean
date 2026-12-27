module

public import BlowupThresholds.Cascade

@[expose] public section

/-! A chain of slower and slower stages runs away (Lemma 13, scalar form). -/

open Set Real Filter Topology

namespace BlowupThresholds.Cascade

theorem pos_of {z z' : ℝ → ℝ} {l T : ℝ}
    (hc : ContinuousOn z (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (h0 : 0 < z 0) (hz : ∀ t ∈ Ioo 0 T, z t ^ 2 - l * z t ≤ z' t) : ∀ t ∈ Icc 0 T, 0 < z t := by
  have hexp : ∀ t, HasDerivAt (fun t => exp (l * t)) (exp (l * t) * l) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul l).exp
  have mono : MonotoneOn (fun t => exp (l * t) * z t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => exp (l * t) * l * z t + exp (l * t) * z' t)
    · exact ContinuousOn.mul (by fun_prop) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hexp t).mul (hd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : 0 ≤ l * z t + z' t := by nlinarith [hz t ht, sq_nonneg (z t)]
      have := mul_nonneg (exp_pos (l * t)).le h1
      linarith
  intro t ht
  have := mono (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, exp_zero, one_mul] at this
  exact pos_of_mul_pos_right (h0.trans_le this) (exp_pos _).le

/-- The limit statement of Lemma 10 with explicit order of the choices. -/
theorem step_unif {b b' : ℝ} (h0 : 0 < b) (h1 : b < 1) (hb : b' < -log (1 - b)) :
    ∃ T > 0, ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ d l l' z₀ : ℝ, 0 < d → d ≤ l → l ≤ d * (1 + η) →
      0 ≤ l' → l' ≤ η * d → b * d ≤ z₀ → 0 ≤ b' → z₀ / l * (1 - exp (-l * (T / d))) < 1 →
      b' ≤ exp (-l' * (T / d)) * -log (1 - z₀ / l * (1 - exp (-l * (T / d)))) := by
  have t1 : Tendsto (fun T : ℝ => -log (1 - b * (1 - exp (-T)))) atTop (𝓝 (-log (1 - b))) := by
    have e : Tendsto (fun T : ℝ => 1 - b * (1 - exp (-T))) atTop (𝓝 (1 - b)) := by
      have := ((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).const_mul b).const_sub 1
      simpa using this
    exact (e.log (by linarith)).neg
  obtain ⟨T, hT, hT0⟩ := ((t1.eventually_const_lt hb).and (eventually_gt_atTop 0)).exists
  have ex : 0 < 1 - exp (-T) := by
    have := exp_lt_exp.2 (show -T < 0 by linarith); rw [exp_zero] at this; linarith
  have ex1 : 1 - exp (-T) < 1 := by have := exp_pos (-T); linarith
  have arg : 0 < 1 - b * (1 - exp (-T)) := by nlinarith
  have t2 : Tendsto (fun η : ℝ => exp (-η * T) * -log (1 - b / (1 + η) * (1 - exp (-T)))) (𝓝 0)
      (𝓝 (-log (1 - b * (1 - exp (-T))))) := by
    have : ContinuousAt (fun η : ℝ => exp (-η * T) * -log (1 - b / (1 + η) * (1 - exp (-T)))) 0 := by
      apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.neg
      apply ContinuousAt.log
      · have q : ContinuousAt (fun η : ℝ => b / (1 + η)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id)
            (by show (1 : ℝ) + 0 ≠ 0; rw [add_zero]; exact one_ne_zero)
        exact continuousAt_const.sub (q.mul continuousAt_const)
      · simpa using arg.ne'
    have h := this.tendsto
    simpa using h
  obtain ⟨e, he, hη⟩ := Metric.eventually_nhds_iff.1 (t2.eventually_const_lt hT)
  refine ⟨T, hT0, e / 2, by positivity, ?_⟩
  intro η h2 h3 d l l' z₀ hd hl1 hl2 hl'0 hl' hz hb'0 harg
  have hl : 0 < l := hd.trans_le hl1
  have main := hη (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos h2]; linarith)
  have hz0 : 0 < z₀ := (mul_pos h0 hd).trans_le hz
  have a1 : b / (1 + η) ≤ z₀ / l := by
    rw [div_le_div_iff₀ (by linarith) hl]
    calc b * l ≤ b * (d * (1 + η)) := mul_le_mul_of_nonneg_left hl2 h0.le
      _ = b * d * (1 + η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (by linarith)
  have a2 : 1 - exp (-T) ≤ 1 - exp (-l * (T / d)) := by
    have : exp (-l * (T / d)) ≤ exp (-T) := by
      apply exp_le_exp.2
      have : T ≤ l * (T / d) := by
        rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith
      linarith
    linarith
  have a3 : b / (1 + η) * (1 - exp (-T)) ≤ z₀ / l * (1 - exp (-l * (T / d))) :=
    mul_le_mul a1 a2 ex.le (by positivity)
  have a4 : -log (1 - b / (1 + η) * (1 - exp (-T)))
      ≤ -log (1 - z₀ / l * (1 - exp (-l * (T / d)))) := by
    apply neg_le_neg
    exact log_le_log (by linarith) (by linarith)
  have a5 : 0 ≤ -log (1 - b / (1 + η) * (1 - exp (-T))) := by
    rw [neg_nonneg]
    apply log_nonpos
    · linarith
    · have : 0 ≤ b / (1 + η) * (1 - exp (-T)) := by positivity
      linarith
  have a6 : exp (-η * T) ≤ exp (-l' * (T / d)) := by
    apply exp_le_exp.2
    have : l' * (T / d) ≤ η * T := by
      rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith
    linarith
  calc b' ≤ exp (-η * T) * -log (1 - b / (1 + η) * (1 - exp (-T))) := main.le
    _ ≤ _ := mul_le_mul a6 a4 a5 (exp_pos _).le

/-- One choice of the constants for all stages. -/
theorem stages (l : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i < l, 0 < b i ∧ b i < 1 ∧ b i < b (i + 1) ∧ b (i + 1) < -log (1 - b i)) :
    ∃ T : ℕ → ℝ, ∃ η > 0, (∀ i, 0 < T i) ∧ ∀ i < l, ∀ d l l' z₀ : ℝ, 0 < d → d ≤ l →
      l ≤ d * (1 + η) → 0 ≤ l' → l' ≤ η * d → b i * d ≤ z₀ →
      z₀ / l * (1 - exp (-l * (T i / d))) < 1 →
      b (i + 1) ≤ exp (-l' * (T i / d)) * -log (1 - z₀ / l * (1 - exp (-l * (T i / d)))) := by
  induction l with
  | zero => exact ⟨fun _ => 1, 1, one_pos, fun _ => one_pos, by simp⟩
  | succ l ih =>
    obtain ⟨T, η, hη, hT, H⟩ := ih fun i hi => hb i (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hb l (by omega)
    obtain ⟨T', hT', η', hη', H'⟩ := step_unif h1 h2 h4
    refine ⟨fun i => if i = l then T' else T i, min η η', lt_min hη hη', ?_, ?_⟩
    · intro i; dsimp only; split_ifs
      · exact hT'
      · exact hT i
    · intro i hi d lam lam' z₀ hd g1 g2 g3 g4 g5 g6
      by_cases hil : i = l
      · subst hil
        simp only [ite_true] at g6 ⊢
        exact H' (min η η') (lt_min hη hη') (min_le_right _ _) d lam lam' z₀ hd g1 g2 g3 g4 g5
          (h1.trans h3).le g6
      · simp only [ite_eq_right hil] at g6 ⊢
        have m := min_le_left η η'
        exact H i (by omega) d lam lam' z₀ hd g1
          (g2.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)) g3
          (g4.trans (mul_le_mul_of_nonneg_right m hd.le)) g5 g6

/-- The chain cannot have a solution for all times. -/
theorem cascade {l : ℕ} {b d lam T : ℕ → ℝ} {η : ℝ} (hT : ∀ i, 0 < T i)
    (hstep : ∀ i < l, ∀ d l l' z₀ : ℝ, 0 < d → d ≤ l →
      l ≤ d * (1 + η) → 0 ≤ l' → l' ≤ η * d → b i * d ≤ z₀ →
      z₀ / l * (1 - exp (-l * (T i / d))) < 1 →
      b (i + 1) ≤ exp (-l' * (T i / d)) * -log (1 - z₀ / l * (1 - exp (-l * (T i / d)))))
    (hbp : ∀ i ≤ l, 0 < b i) (hd : ∀ i ≤ l, 1 ≤ d i) (hdl : ∀ i ≤ l, d i ≤ lam i)
    (h1 : ∀ i < l, lam i ≤ d i * (1 + η)) (h2 : ∀ i < l, lam (i + 1) ≤ η * d i)
    (hlast : lam l < b l * d l) :
    ∃ E > 0, ¬ ∃ z z' : ℕ → ℝ → ℝ, b 0 * d 0 ≤ z 0 0 ∧
      (∀ i ≤ l, ContinuousOn (z i) (Icc 0 E) ∧ (∀ t ∈ Ioo 0 E, HasDerivAt (z i) (z' i t) t) ∧
        (∀ t ∈ Icc 0 E, 0 ≤ z i t) ∧ ∀ t ∈ Ioo 0 E, z i t ^ 2 - lam i * z i t ≤ z' i t) ∧
      ∀ i < l, ∀ t ∈ Ioo 0 E, d (i + 1) * z i t - lam (i + 1) * z (i + 1) t ≤ z' (i + 1) t := by
  have hll : 1 ≤ lam l := (hd l le_rfl).trans (hdl l le_rfl)
  have hz0 : 0 < b l * d l := by linarith
  -- time needed by the last stage
  obtain ⟨E₁, hE₁, hE₁'⟩ : ∃ E₁ > 0, lam l / (b l * d l) < 1 - exp (-lam l * E₁) := by
    have t : Tendsto (fun x : ℝ => 1 - exp (-lam l * x)) atTop (𝓝 (1 - 0)) := by
      apply Tendsto.const_sub
      apply tendsto_exp_atBot.comp
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    rw [sub_zero] at t
    obtain ⟨x, hx, hx0⟩ := ((t.eventually_const_lt ((div_lt_one hz0).2 hlast)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨x, hx0, hx⟩
  let τ : ℕ → ℝ := fun i => ∑ j ∈ Finset.range i, T j
  have τm : ∀ i j, i ≤ j → τ i ≤ τ j := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ => (hT k).le
  have τ0 : ∀ i, 0 ≤ τ i := fun i => Finset.sum_nonneg fun k _ => (hT k).le
  refine ⟨τ l + E₁, by have := τ0 l; linarith, ?_⟩
  rintro ⟨z, z', init, hz, hy⟩
  set E := τ l + E₁ with hE
  -- shifting the time
  have shc : ∀ i ≤ l, ∀ s r, 0 ≤ s → s + r ≤ E →
      ContinuousOn (fun t => z i (s + t)) (Icc 0 r) := fun i hi s r hs hr =>
    (hz i hi).1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have shm : ∀ s r t, 0 ≤ s → s + r ≤ E → t ∈ Ioo 0 r → s + t ∈ Ioo 0 E := fun s r t hs hr ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have shd : ∀ i ≤ l, ∀ s r, 0 ≤ s → s + r ≤ E → ∀ t ∈ Ioo 0 r,
      HasDerivAt (fun t => z i (s + t)) (z' i (s + t)) t := fun i hi s r hs hr t ht =>
    ((hz i hi).2.1 _ (shm s r t hs hr ht)).comp_const_add s t
  have reach : ∀ i ≤ l, ∃ s, 0 ≤ s ∧ s ≤ τ i ∧ b i * d i ≤ z i s := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, le_rfl, τ0 0, init⟩
    | succ i ih =>
      intro hi
      obtain ⟨s, s0, s1, s2⟩ := ih (by omega)
      have hil : i < l := by omega
      have di := hd i (by omega)
      have dp : 0 < d i := by linarith
      have lp : 0 < lam i := dp.trans_le (hdl i (by omega))
      have hr0 : 0 < T i / d i := div_pos (hT i) dp
      have hrT : T i / d i ≤ T i := div_le_self (hT i).le di
      have t1 : τ (i + 1) = τ i + T i := Finset.sum_range_succ _ _
      have t2 := τm (i + 1) l hi
      have hrE : s + T i / d i ≤ E := by linarith
      have p0 : 0 < z i (s + 0) := by
        rw [add_zero]; exact (mul_pos (hbp i (by omega)) dp).trans_le s2
      have hzR : ∀ t ∈ Ioo 0 (T i / d i),
          z i (s + t) ^ 2 - lam i * z i (s + t) ≤ z' i (s + t) :=
        fun t ht => (hz i (by omega)).2.2.2 _ (shm s _ t s0 hrE ht)
      have hpos := pos_of (shc i (by omega) s _ s0 hrE) (shd i (by omega) s _ s0 hrE) p0 hzR
      have hlp : 0 ≤ lam (i + 1) := by linarith [hd (i + 1) hi, hdl (i + 1) hi]
      have hdp : 0 < d (i + 1) := by linarith [hd (i + 1) hi]
      have bu := blow_up lp hr0.le (shc i (by omega) s _ s0 hrE) (shd i (by omega) s _ s0 hrE)
        hpos hzR
      have st := step (z := fun t => z i (s + t)) (z' := fun t => z' i (s + t))
        (y := fun t => z (i + 1) (s + t)) (y' := fun t => z' (i + 1) (s + t))
        lp hlp hdp.le hr0.le (shc i (by omega) s _ s0 hrE) (shd i (by omega) s _ s0 hrE)
        hpos hzR (shc (i + 1) hi s _ s0 hrE) (shd (i + 1) hi s _ s0 hrE)
        ((hz (i + 1) hi).2.2.1 _ ⟨by linarith, by linarith⟩)
        (fun t ht => hy i hil _ (shm s _ t s0 hrE ht))
      simp only [add_zero] at bu st p0
      have g := hstep i hil (d i) (lam i) (lam (i + 1)) (z i s) dp (hdl i (by omega)) (h1 i hil)
        hlp (h2 i hil) s2 (by
          rw [lt_div_iff₀ p0] at bu
          rw [div_mul_eq_mul_div, div_lt_one lp]
          linarith)
      refine ⟨s + T i / d i, by linarith, by linarith, ?_⟩
      calc b (i + 1) * d (i + 1)
          ≤ exp (-lam (i + 1) * (T i / d i))
            * -log (1 - z i s / lam i * (1 - exp (-lam i * (T i / d i)))) * d (i + 1) :=
            mul_le_mul_of_nonneg_right g hdp.le
        _ = exp (-lam (i + 1) * (T i / d i))
            * (d (i + 1) * -log (1 - z i s / lam i * (1 - exp (-lam i * (T i / d i))))) := by ring
        _ ≤ _ := st
  obtain ⟨s, s0, s1, s2⟩ := reach l le_rfl
  have hrE : s + E₁ ≤ E := by linarith
  have lp : 0 < lam l := by linarith
  have p0 : 0 < z l (s + 0) := by rw [add_zero]; exact hz0.trans_le s2
  have hzR : ∀ t ∈ Ioo 0 E₁, z l (s + t) ^ 2 - lam l * z l (s + t) ≤ z' l (s + t) :=
    fun t ht => (hz l le_rfl).2.2.2 _ (shm s _ t s0 hrE ht)
  have hpos := pos_of (shc l le_rfl s _ s0 hrE) (shd l le_rfl s _ s0 hrE) p0 hzR
  have bu := blow_up lp hE₁.le (shc l le_rfl s _ s0 hrE) (shd l le_rfl s _ s0 hrE) hpos hzR
  simp only [add_zero] at bu
  have : lam l / z l s ≤ lam l / (b l * d l) := div_le_div_of_nonneg_left lp.le hz0 s2
  linarith

end BlowupThresholds.Cascade
