module

public import BlowupThresholds.Model

@[expose] public section

/-! The star stays bounded (Lemma 14), by an explicit supersolution. -/

open Real Filter Topology

namespace BlowupThresholds.Star

open Model

variable {n : ℕ}

theorem rhs_fill {q : Fin (n + 1) → ℕ} {W : Fin (n + 1) → Fin (n + 1) → ℝ} {D c : ℝ}
    (z : Fin (n + 1) → ℝ) (g) :
    Flow.rhs (Net.M q (Hub.fill q W D)) c z g = Flow.rhs (Net.M q W) c z g := by
  unfold Flow.rhs
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : g = k
  · subst h; simp
  · rw [Hub.M_fill h]

/-- The supersolution. -/
noncomputable def sup (ρ : Fin n → ℝ) (m : ℝ) (t : ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons (m / 80 * exp (-(m / 2) * t) + 1 / 4 * exp (-(1 / 4) * t))
    (Fin.cons (1 / 5 * exp (-(1 / 4) * t) - 1 / 40 * exp (-(m / 2) * t))
      fun i => ρ i * (1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-(m / 2) * t)))

noncomputable def sup' (ρ : Fin n → ℝ) (m : ℝ) (t : ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons (m / 80 * (exp (-(m / 2) * t) * -(m / 2)) + 1 / 4 * (exp (-(1 / 4) * t) * -(1 / 4)))
    (Fin.cons (1 / 5 * (exp (-(1 / 4) * t) * -(1 / 4)) - 1 / 40 * (exp (-(m / 2) * t) * -(m / 2)))
      fun i => ρ i * (1 / 2 * (exp (-(1 / 4) * t) * -(1 / 4))
        - 1 / 40 * (exp (-(m / 2) * t) * -(m / 2))))

theorem star_survives {ρ : Fin n → ℝ} {m : ℕ} {a : Fin n → ℕ} {D a₀ : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hW : ∀ g k, 0 ≤ Hub.fill (hubq m a) (hubW ρ fun _ _ => 0) D g k)
    (hm : 20 * (∑ j, ρ j * a j * ρ j) + 100 ≤ m) (h0 : 0 ≤ a₀) (h1 : a₀ ≤ m / 80) :
    ∃ z : ℝ → Fin (n + 2) → ℝ, z 0 = (Fin.cons a₀ fun _ => 0 : Fin (n + 2) → ℝ) ∧
      (∀ T, Flow.IsSol (Net.M (hubq m a) (Hub.fill (hubq m a) (hubW ρ fun _ _ => 0) D)) 1 T z) ∧
      ∀ g, Tendsto (fun t => z t g) atTop (𝓝 0) := by
  have hC0 : 0 ≤ ∑ j, ρ j * a j * ρ j := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hρ j) (Nat.cast_nonneg _)) (hρ j)
  have hA0 : 0 ≤ ∑ j, ρ j * (a j : ℝ) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hρ j) (Nat.cast_nonneg _)
  have hS0 : 0 ≤ ∑ j, ρ j := Finset.sum_nonneg fun j _ => hρ j
  set C := ∑ j, ρ j * a j * ρ j with hC
  have m100 : (100 : ℝ) ≤ m := by linarith
  have hexp : ∀ k t : ℝ, HasDerivAt (fun t => exp (k * t)) (exp (k * t) * k) t := fun k t => by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  have ee : ∀ t : ℝ, 0 ≤ t → 0 < exp (-((m : ℝ) / 2) * t) ∧
      exp (-((m : ℝ) / 2) * t) ≤ exp (-(1 / 4) * t) ∧ exp (-(1 / 4 : ℝ) * t) ≤ 1 := by
    intro t ht
    refine ⟨exp_pos _, exp_le_exp.2 (by nlinarith), ?_⟩
    exact exp_le_one_iff.2 (by linarith)
  have lim : ∀ k : ℝ, 0 < k → Tendsto (fun t => exp (-k * t)) atTop (𝓝 0) := fun k hk =>
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  obtain ⟨z, e0, e1, e2⟩ := Flow.survive (M := Net.M (hubq m a)
      (Hub.fill (hubq m a) (hubW ρ fun _ _ => 0) D)) (c := 1) (R := m + ∑ j, ρ j)
    (fun g k => mul_nonneg (hW g k) (Nat.cast_nonneg _)) zero_le_one (by positivity)
    (w := sup ρ m) (w' := sup' ρ m)
    (by
      intro t
      refine cases2 ?_ ?_ fun i => ?_
      · exact ((hexp _ t).const_mul _).add ((hexp _ t).const_mul _)
      · exact ((hexp _ t).const_mul _).sub ((hexp _ t).const_mul _)
      · exact (((hexp _ t).const_mul _).sub ((hexp _ t).const_mul _)).const_mul _)
    (by
      intro t ht g
      obtain ⟨p1, p2, p3⟩ := ee t ht
      rw [rhs_fill]
      revert g
      refine cases2 ?_ ?_ fun i => ?_
      · rw [Flow.rhs, sum2]
        show Net.M (hubq m a) _ 0 0 * _ + (Net.M (hubq m a) _ 0 1 *
          ((1 / 5 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t))
            - ((m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t) + 1 / 4 * exp (-(1 / 4) * t)))
          + ∑ i : Fin n, Net.M (hubq m a) _ 0 i.succ.succ *
            (ρ i * (1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t))
              - ((m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t) + 1 / 4 * exp (-(1 / 4) * t))))
          - 1 * ((m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t) + 1 / 4 * exp (-(1 / 4) * t))
          + ((m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t) + 1 / 4 * exp (-(1 / 4) * t)) ^ 2
          ≤ (m : ℝ) / 80 * (exp (-((m : ℝ) / 2) * t) * -((m : ℝ) / 2))
            + 1 / 4 * (exp (-(1 / 4) * t) * -(1 / 4))
        simp only [Net.M, w00, w01, w0, q0, q1, q2, zero_mul, zero_add, one_mul]
        set x := exp (-((m : ℝ) / 2) * t)
        set y := exp (-(1 / 4 : ℝ) * t)
        have xy : 0 ≤ x * y := by positivity
        have s : ∑ i : Fin n, ρ i * a i * (ρ i * (1 / 2 * y - 1 / 40 * x)
            - ((m : ℝ) / 80 * x + 1 / 4 * y)) ≤ C * (1 / 2 * y) := by
          rw [hC, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i _
          have k1 : 0 ≤ ρ i * a i := mul_nonneg (hρ i) (Nat.cast_nonneg _)
          rw [mul_assoc (ρ i * a i)]
          apply mul_le_mul_of_nonneg_left _ k1
          have := mul_nonneg (hρ i) p1.le
          have : 0 ≤ (m : ℝ) / 80 * x + 1 / 4 * y := by positivity
          nlinarith
        have y0 : 0 < y := p1.trans_le p2
        have b1 : C * y ≤ (m - 100) / 20 * y := mul_le_mul_of_nonneg_right (by linarith) y0.le
        have b2 : x * x ≤ x := by nlinarith
        have b3 : x * y ≤ x := by nlinarith
        have b4 : y * y ≤ y := by nlinarith
        have b5 : (m : ℝ) ^ 2 * (x * x) ≤ (m : ℝ) ^ 2 * x :=
          mul_le_mul_of_nonneg_left b2 (by positivity)
        have b6 : (m : ℝ) * (x * y) ≤ (m : ℝ) * x := mul_le_mul_of_nonneg_left b3 (by positivity)
        have b7 : (100 : ℝ) * (m * x) ≤ m * (m * x) :=
          mul_le_mul_of_nonneg_right m100 (by positivity)
        have b8 : 0 ≤ (m : ℝ) * x := by positivity
        nlinarith
      · rw [Flow.rhs, sum2]
        show Net.M (hubq m a) _ 1 0 * (((m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t)
            + 1 / 4 * exp (-(1 / 4) * t))
            - (1 / 5 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t)))
          + (Net.M (hubq m a) _ 1 1 * _ + ∑ i : Fin n, Net.M (hubq m a) _ 1 i.succ.succ * _)
          - 1 * (1 / 5 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t))
          + (1 / 5 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t)) ^ 2
          ≤ 1 / 5 * (exp (-(1 / 4) * t) * -(1 / 4))
            - 1 / 40 * (exp (-((m : ℝ) / 2) * t) * -((m : ℝ) / 2))
        simp only [Net.M, w10, w11, w1, q0, q1, q2, zero_mul, zero_add, one_mul,
          Finset.sum_const_zero, add_zero, Nat.cast_one]
        set x := exp (-((m : ℝ) / 2) * t)
        set y := exp (-(1 / 4 : ℝ) * t)
        have y0 : 0 < y := p1.trans_le p2
        have r0 : 0 ≤ 1 / 5 * y - 1 / 40 * x := by linarith
        have r1 : 1 / 5 * y - 1 / 40 * x ≤ 1 / 5 := by linarith
        have := mul_le_mul_of_nonneg_left r1 r0
        nlinarith
      · rw [Flow.rhs, sum2]
        show Net.M (hubq m a) _ i.succ.succ 0 * (((m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t)
            + 1 / 4 * exp (-(1 / 4) * t))
            - ρ i * (1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t)))
          + (Net.M (hubq m a) _ i.succ.succ 1 * _
            + ∑ j : Fin n, Net.M (hubq m a) _ i.succ.succ j.succ.succ * _)
          - 1 * (ρ i * (1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t)))
          + (ρ i * (1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t))) ^ 2
          ≤ ρ i * (1 / 2 * (exp (-(1 / 4) * t) * -(1 / 4))
            - 1 / 40 * (exp (-((m : ℝ) / 2) * t) * -((m : ℝ) / 2)))
        simp only [Net.M, w20, w21, w2, q0, q1, q2, zero_mul, zero_add, one_mul, mul_one,
          Finset.sum_const_zero, add_zero, Nat.cast_one]
        set x := exp (-((m : ℝ) / 2) * t)
        set y := exp (-(1 / 4 : ℝ) * t)
        have y0 : 0 < y := p1.trans_le p2
        have r := hρ i
        set v := 1 / 2 * y - 1 / 40 * x with hv
        have v0 : 0 ≤ v := by rw [hv]; linarith
        have v1 : v ≤ 1 / 2 := by rw [hv]; linarith
        have v2 : v * v ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right v1 v0
        have main : (m : ℝ) / 80 * x + 1 / 4 * y - ρ i * v - v + ρ i * (v * v)
            ≤ 1 / 2 * (y * -(1 / 4)) - 1 / 40 * (x * -((m : ℝ) / 2)) := by
          have k : ρ i * (v * v) ≤ ρ i * (1 / 2 * v) := mul_le_mul_of_nonneg_left v2 r
          have k2 : 0 ≤ ρ i * v := mul_nonneg r v0
          have k3 : (m : ℝ) / 80 * x + 1 / 4 * y - v
              ≤ 1 / 2 * (y * -(1 / 4)) - 1 / 40 * (x * -((m : ℝ) / 2)) := by
            rw [hv]; nlinarith
          linarith
        have := mul_le_mul_of_nonneg_left main r
        nlinarith)
    (by
      intro t ht
      obtain ⟨p1, p2, p3⟩ := ee t ht
      have p4 := p1.trans_le p2
      have mx : (m : ℝ) / 80 * exp (-((m : ℝ) / 2) * t) ≤ m / 80 * 1 :=
        mul_le_mul_of_nonneg_left (p2.trans p3) (by positivity)
      refine cases2 ?_ ?_ fun i => ?_
      · exact ⟨by show 0 ≤ (m : ℝ) / 80 * _ + _; positivity,
          by show (m : ℝ) / 80 * _ + 1 / 4 * _ ≤ _; linarith⟩
      · exact ⟨by show 0 ≤ 1 / 5 * _ - 1 / 40 * _; linarith,
          by show 1 / 5 * _ - 1 / 40 * _ ≤ _; linarith⟩
      · have le1 : ρ i ≤ ∑ j, ρ j := Finset.single_le_sum (fun j _ => hρ j) (Finset.mem_univ i)
        refine ⟨by show 0 ≤ ρ i * (1 / 2 * _ - 1 / 40 * _); exact mul_nonneg (hρ i) (by linarith),
          ?_⟩
        show ρ i * (1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t)) ≤ _
        have := mul_le_mul_of_nonneg_left
          (show 1 / 2 * exp (-(1 / 4) * t) - 1 / 40 * exp (-((m : ℝ) / 2) * t) ≤ 1 by linarith)
          (hρ i)
        linarith)
    (z₀ := (Fin.cons a₀ fun _ => 0 : Fin (n + 2) → ℝ))
    (cases2 h0 le_rfl fun _ => le_rfl)
    (by
      refine cases2 ?_ ?_ fun i => ?_
      · show a₀ ≤ (m : ℝ) / 80 * exp (-((m : ℝ) / 2) * 0) + 1 / 4 * exp (-(1 / 4) * 0)
        simp only [mul_zero, exp_zero]; linarith
      · show (0 : ℝ) ≤ 1 / 5 * exp (-(1 / 4) * 0) - 1 / 40 * exp (-((m : ℝ) / 2) * 0)
        simp only [mul_zero, exp_zero]; norm_num
      · show (0 : ℝ) ≤ ρ i * (1 / 2 * exp (-(1 / 4) * 0) - 1 / 40 * exp (-((m : ℝ) / 2) * 0))
        simp only [mul_zero, exp_zero]; exact mul_nonneg (hρ i) (by norm_num))
  refine ⟨z, e0, e1, fun g => ?_⟩
  have l1 := lim ((m : ℝ) / 2) (by positivity)
  have l2 := lim (1 / 4) (by norm_num)
  have up : Tendsto (fun t => sup ρ m t g) atTop (𝓝 0) := by
    revert g
    refine cases2 ?_ ?_ fun i => ?_
    · have := (l1.const_mul ((m : ℝ) / 80)).add (l2.const_mul (1 / 4))
      simp only [mul_zero, add_zero] at this
      exact this
    · have := (l2.const_mul (1 / 5)).sub (l1.const_mul (1 / 40))
      simp only [mul_zero, sub_zero] at this
      exact this
    · have := ((l2.const_mul (1 / 2)).sub (l1.const_mul (1 / 40))).const_mul (ρ i)
      simp only [mul_zero, sub_zero] at this
      exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    ((eventually_ge_atTop 0).mono fun t ht => (e2 t ht g).1)
    ((eventually_ge_atTop 0).mono fun t ht => (e2 t ht g).2)

end BlowupThresholds.Star
