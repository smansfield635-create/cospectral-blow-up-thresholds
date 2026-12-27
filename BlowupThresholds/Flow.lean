module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The equation `z' = -Lz - cz + z²` on finitely many vertices: comparison and existence. -/

open Set Real Filter Topology

namespace BlowupThresholds.Flow

variable {G : Type*} [Fintype G]

/-- Right-hand side for the weights `M`. -/
def rhs (M : G → G → ℝ) (c : ℝ) (z : G → ℝ) (g : G) : ℝ :=
  ∑ k, M g k * (z k - z g) - c * z g + z g ^ 2

/-- `z` solves the equation on `[0,T]`. -/
def IsSol (M : G → G → ℝ) (c T : ℝ) (z : ℝ → G → ℝ) : Prop :=
  ∀ g, ContinuousOn (fun t => z t g) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => z t g) (rhs M c (z t) g) t

theorem gron {f f' : ℝ → ℝ} {K T : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hK : ∀ t ∈ Ioo 0 T, f' t ≤ K * f t)
    (h0 : f 0 ≤ 0) : ∀ t ∈ Icc 0 T, f t ≤ 0 := by
  have hexp : ∀ t, HasDerivAt (fun t => exp (-K * t)) (exp (-K * t) * -K) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (-K)).exp
  have an : AntitoneOn (fun t => exp (-K * t) * f t) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => exp (-K * t) * -K * f t + exp (-K * t) * f' t)
    · exact ContinuousOn.mul (by fun_prop) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hexp t).mul (hd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := mul_nonneg (exp_pos (-K * t)).le (sub_nonneg.2 (hK t ht))
      nlinarith
  intro t ht
  have := an (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, exp_zero, one_mul] at this
  by_contra h
  have := mul_pos (exp_pos (-K * t)) (not_le.1 h)
  linarith

theorem hasDerivAt_sqp (s : ℝ) : HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [max_eq_right (le_of_lt (mem_Iio.1 hx))]
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h2 : (fun h : ℝ => max h 0 ^ 2) =O[𝓝 0] fun h => h ^ 2 := by
      apply Asymptotics.IsBigO.of_bound 1
      refine Eventually.of_forall fun x => ?_
      rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx]; nlinarith [sq_nonneg x]
      · rw [max_eq_left hx]
    exact h2.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 s
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    show max x 0 ^ 2 = x ^ 2
    rw [max_eq_left (le_of_lt (mem_Ioi.1 hx))]

/-- Comparison: what starts below `0` stays below `0`. -/
theorem compare {M : G → G → ℝ} (hM : ∀ g k, 0 ≤ M g k) {κ T : ℝ} {v v' : ℝ → G → ℝ}
    (hc : ∀ g, ContinuousOn (fun t => v t g) (Icc 0 T))
    (hd : ∀ g, ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => v t g) (v' t g) t) (h0 : ∀ g, v 0 g ≤ 0)
    (H : ∀ t ∈ Ioo 0 T, ∀ g, max (v t g) 0 * v' t g ≤
      ∑ k, M g k * (max (v t g) 0 * max (v t k) 0) + κ * max (v t g) 0 ^ 2) :
    ∀ t ∈ Icc 0 T, ∀ g, v t g ≤ 0 := by
  have key := gron (f := fun t => ∑ g, max (v t g) 0 ^ 2)
    (f' := fun t => ∑ g, 2 * max (v t g) 0 * v' t g) (K := 2 * (∑ g, ∑ k, M g k) + 2 * κ) (T := T)
    (by
      apply continuousOn_finsetSum
      intro g _
      exact ((hc g).sup continuousOn_const).pow 2)
    (by
      intro t ht
      apply HasDerivAt.fun_sum
      intro g _
      exact (hasDerivAt_sqp (v t g)).comp t (hd g t ht))
    (by
      intro t ht
      set p : G → ℝ := fun g => max (v t g) 0 with hp
      have pn : ∀ g, 0 ≤ p g := fun g => le_max_right _ _
      have ps : ∀ g, p g ^ 2 ≤ ∑ g, p g ^ 2 := fun g =>
        Finset.single_le_sum (f := fun g => p g ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ g)
      have b1 : ∀ g, 2 * p g * v' t g ≤ 2 * (∑ k, M g k) * (∑ g, p g ^ 2) + 2 * κ * p g ^ 2 := by
        intro g
        have h1 := H t ht g
        have h2 : ∑ k, M g k * (p g * p k) ≤ (∑ k, M g k) * (∑ g, p g ^ 2) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (hM g k)
          nlinarith [ps g, ps k, sq_nonneg (p g - p k)]
        nlinarith
      calc _ ≤ ∑ g, (2 * (∑ k, M g k) * (∑ g, p g ^ 2) + 2 * κ * p g ^ 2) :=
            Finset.sum_le_sum fun g _ => b1 g
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
            ring)
    (by
      apply Finset.sum_nonpos
      intro g _
      simp [max_eq_right (h0 g)])
  intro t ht g
  have h1 := key t ht
  have h2 := Finset.single_le_sum (f := fun g => max (v t g) 0 ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ g)
  have h3 : max (v t g) 0 ^ 2 ≤ 0 := h2.trans h1
  have h4 : max (v t g) 0 = 0 := by nlinarith [sq_nonneg (max (v t g) 0)]
  exact max_eq_right_iff.1 h4

theorem nonneg {M : G → G → ℝ} (hM : ∀ g k, 0 ≤ M g k) {c T : ℝ} (hc : 0 ≤ c) {z : ℝ → G → ℝ}
    (hz : IsSol M c T z) (h0 : ∀ g, 0 ≤ z 0 g) : ∀ t ∈ Icc 0 T, ∀ g, 0 ≤ z t g := by
  have := compare hM (κ := 0) (v := fun t g => -z t g) (v' := fun t g => -rhs M c (z t) g) (T := T)
    (fun g => (hz g).1.neg) (fun g t ht => ((hz g).2 t ht).neg) (fun g => by simpa using h0 g)
    (by
      intro t ht g
      rcases le_total (-z t g) 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]
        have e : -z t g * -rhs M c (z t) g
            = ∑ k, M g k * (-z t g * (z t g - z t k)) + -z t g * (c * z t g - z t g ^ 2) := by
          have : ∑ k, M g k * (-z t g * (z t g - z t k))
              = z t g * ∑ k, M g k * (z t k - z t g) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          rw [this, rhs]; ring
        rw [e]
        have h1 : ∑ k, M g k * (-z t g * (z t g - z t k))
            ≤ ∑ k, M g k * (-z t g * max (-z t k) 0) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (hM g k)
          apply mul_le_mul_of_nonneg_left _ h
          have := le_max_left (-z t k) 0
          linarith
        have h2 : -z t g * (c * z t g - z t g ^ 2) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos h
          have := mul_nonneg hc h
          nlinarith [sq_nonneg (z t g)]
        linarith)
  intro t ht g
  linarith [this t ht g]

/-- Cut off to `[0,R]`. -/
noncomputable def clip (R : ℝ) (z : G → ℝ) (g : G) : ℝ := max 0 (min (z g) R)

theorem clip_mem {R : ℝ} (hR : 0 ≤ R) (z : G → ℝ) (g : G) : 0 ≤ clip R z g ∧ clip R z g ≤ R :=
  ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩

theorem clip_eq {R : ℝ} {z : G → ℝ} {g : G} (h0 : 0 ≤ z g) (h1 : z g ≤ R) : clip R z g = z g := by
  rw [clip, min_eq_left h1, max_eq_right h0]

theorem clip_dist (R : ℝ) (z y : G → ℝ) (g : G) : |clip R z g - clip R y g| ≤ dist z y := by
  have h1 : |clip R z g - clip R y g| ≤ |z g - y g| := by
    unfold clip
    rw [max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))
  exact h1.trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist z y g)

theorem clip_lip {M : G → G → ℝ} (hM : ∀ g k, 0 ≤ M g k) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (z y : G → ℝ) : dist (rhs M c (clip R z)) (rhs M c (clip R y))
      ≤ (2 * (∑ g, ∑ k, M g k) + c + 2 * R) * dist z y := by
  have hm : ∀ g, ∑ k, M g k ≤ ∑ g, ∑ k, M g k := fun g =>
    Finset.single_le_sum (f := fun g => ∑ k, M g k)
      (fun i _ => Finset.sum_nonneg fun k _ => hM i k) (Finset.mem_univ g)
  have hm0 : 0 ≤ ∑ g, ∑ k, M g k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hM i k
  have hd : 0 ≤ dist z y := dist_nonneg
  rw [dist_pi_le_iff (by positivity)]
  intro g
  rw [Real.dist_eq]
  have cd := fun k => abs_le.1 (clip_dist R z y k)
  obtain ⟨a1, a2⟩ := clip_mem hR z g
  obtain ⟨b1, b2⟩ := clip_mem hR y g
  set d := dist z y
  have e : rhs M c (clip R z) g - rhs M c (clip R y) g
      = ∑ k, M g k * ((clip R z k - clip R y k) - (clip R z g - clip R y g))
        + (clip R z g - clip R y g) * (clip R z g + clip R y g - c) := by
    have : ∑ k, M g k * ((clip R z k - clip R y k) - (clip R z g - clip R y g))
        = ∑ k, M g k * (clip R z k - clip R z g) - ∑ k, M g k * (clip R y k - clip R y g) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, rhs, rhs]; ring
  rw [e]
  have s1 : |∑ k, M g k * ((clip R z k - clip R y k) - (clip R z g - clip R y g))|
      ≤ (∑ k, M g k) * (2 * d) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (hM g k)]
    apply mul_le_mul_of_nonneg_left _ (hM g k)
    rw [abs_le]
    constructor <;> linarith [(cd k).1, (cd k).2, (cd g).1, (cd g).2]
  have s2 : |(clip R z g - clip R y g) * (clip R z g + clip R y g - c)| ≤ d * (2 * R + c) := by
    rw [abs_mul]
    apply mul_le_mul (clip_dist R z y g) _ (abs_nonneg _) hd
    rw [abs_le]; constructor <;> linarith
  refine (abs_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_right (hm g) (by positivity : 0 ≤ 2 * d)
  linarith

theorem clip_bound {M : G → G → ℝ} (hM : ∀ g k, 0 ≤ M g k) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (z : G → ℝ) : ‖rhs M c (clip R z)‖ ≤ (∑ g, ∑ k, M g k) * R + c * R + R ^ 2 := by
  have hm : ∀ g, ∑ k, M g k ≤ ∑ g, ∑ k, M g k := fun g =>
    Finset.single_le_sum (f := fun g => ∑ k, M g k)
      (fun i _ => Finset.sum_nonneg fun k _ => hM i k) (Finset.mem_univ g)
  have hm0 : 0 ≤ ∑ g, ∑ k, M g k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hM i k
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro g
  rw [Real.norm_eq_abs, rhs]
  obtain ⟨a1, a2⟩ := clip_mem hR z g
  have s1 : |∑ k, M g k * (clip R z k - clip R z g)| ≤ (∑ k, M g k) * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (hM g k)]
    apply mul_le_mul_of_nonneg_left _ (hM g k)
    obtain ⟨b1, b2⟩ := clip_mem hR z k
    rw [abs_le]; constructor <;> linarith
  have s2 := mul_le_mul_of_nonneg_right (hm g) hR
  have s3 := mul_le_mul_of_nonneg_left a2 hc
  have s4 := mul_nonneg hc a1
  have s5 : clip R z g ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ a1 a2 2
  have s6 := abs_le.1 s1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (clip R z g), sq_nonneg R, mul_nonneg hc hR]

/-- The cut-off equation has a solution for all times. -/
theorem clip_global {M : G → G → ℝ} (hM : ∀ g k, 0 ≤ M g k) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (z₀ : G → ℝ) : ∃ z : ℝ → G → ℝ, z 0 = z₀ ∧ ∀ T, ContinuousOn z (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt z (rhs M c (clip R (z t))) t := by
  set F : (G → ℝ) → (G → ℝ) := fun z => rhs M c (clip R z) with hF
  have hm0 : 0 ≤ ∑ g, ∑ k, M g k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hM i k
  set K : NNReal := ⟨2 * (∑ g, ∑ k, M g k) + c + 2 * R, by positivity⟩
  set L : NNReal := ⟨(∑ g, ∑ k, M g k) * R + c * R + R ^ 2, by positivity⟩
  have hK : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun z y => clip_lip hM hc hR z y
  have ex : ∀ n : ℕ, ∃ α : ℝ → G → ℝ, α 0 = z₀ ∧ ∀ t ∈ Icc (0 : ℝ) (n + 1),
      HasDerivWithinAt α (F (α t)) (Icc (0 : ℝ) (n + 1)) t := by
    intro n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have pl : IsPicardLindelof (fun _ => F) (⟨0, left_mem_Icc.2 hn⟩ : Icc (0 : ℝ) (n + 1)) z₀
        (L * (n + 1)) 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · intro x _; exact clip_bound hM hc hR x
      · exact hK.lipschitzOnWith
      · simp [max_eq_left hn]
    exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α h0 hα using ex
  have agree : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc (0 : ℝ) (n + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) + 1 ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    have sub : Icc (0 : ℝ) (n + 1) ⊆ Icc (0 : ℝ) (m + 1) := Icc_subset_Icc_right hnm'
    apply ODE_solution_unique (v := fun _ => F) (K := K) (fun _ => hK)
    · exact fun t ht => (hα n t ht).continuousWithinAt
    · intro t ht
      exact (hα n t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
    · exact fun t ht => ((hα m t (sub ht)).mono sub).continuousWithinAt
    · intro t ht
      exact ((hα m t (sub (Ico_subset_Icc_self ht))).mono sub).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
    · rw [h0, h0]
  let z : ℝ → G → ℝ := fun t => α ⌊t⌋₊ t
  have hz : ∀ n : ℕ, EqOn z (α n) (Icc (0 : ℝ) (n + 1)) := by
    intro n t ht
    have h1 : t ∈ Icc (0 : ℝ) ((⌊t⌋₊ : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    rcases le_total ⌊t⌋₊ n with h | h
    · exact agree _ _ h h1
    · exact (agree _ _ h ht).symm
  refine ⟨z, by simp [z, h0], fun T => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have hn' : T ≤ n + 1 := by linarith
  have sub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) (n + 1) := Icc_subset_Icc_right hn'
  constructor
  · have : ContinuousOn (α n) (Icc 0 T) :=
      fun t ht => ((hα n t (sub ht)).mono sub).continuousWithinAt
    exact this.congr fun t ht => hz n (sub ht)
  · intro t ht
    have m1 : t ∈ Icc (0 : ℝ) (n + 1) := sub (Ioo_subset_Icc_self ht)
    have h1 := (hα n t m1).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hn'))
    rw [← hz n m1] at h1
    apply h1.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 (ht.2.trans_le hn')] with s hs using hz n hs

/-- Below a supersolution the equation has a solution for all times. -/
theorem survive {M : G → G → ℝ} (hM : ∀ g k, 0 ≤ M g k) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    {w w' : ℝ → G → ℝ} (hw : ∀ t g, HasDerivAt (fun t => w t g) (w' t g) t)
    (hsup : ∀ t, 0 ≤ t → ∀ g, rhs M c (w t) g ≤ w' t g)
    (hwR : ∀ t, 0 ≤ t → ∀ g, 0 ≤ w t g ∧ w t g ≤ R)
    {z₀ : G → ℝ} (h0 : ∀ g, 0 ≤ z₀ g) (h1 : ∀ g, z₀ g ≤ w 0 g) :
    ∃ z : ℝ → G → ℝ, z 0 = z₀ ∧ (∀ T, IsSol M c T z) ∧
      ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g ∧ z t g ≤ w t g := by
  obtain ⟨z, e0, hz⟩ := clip_global hM hc hR z₀
  have zc : ∀ T g, ContinuousOn (fun t => z t g) (Icc 0 T) := fun T g =>
    (continuous_apply g).comp_continuousOn (hz T).1
  have zd : ∀ T, ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (rhs M c (clip R (z t)) g) t :=
    fun T t ht g => hasDerivAt_pi.1 ((hz T).2 t ht) g
  have low : ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g := by
    intro T hT g
    have := compare hM (κ := 0) (v := fun t g => -z t g)
      (v' := fun t g => -rhs M c (clip R (z t)) g) (T := T)
      (fun g => (zc T g).neg) (fun g t ht => (zd T t ht g).neg)
      (fun g => by simpa [e0] using h0 g)
      (by
        intro t ht g
        rcases le_total (-z t g) 0 with h | h
        · simp [max_eq_right h]
        · rw [max_eq_left h]
          have hcl : clip R (z t) g = 0 := by
            rw [clip, max_eq_left]
            exact (min_le_left _ _).trans (by linarith)
          have : 0 ≤ rhs M c (clip R (z t)) g := by
            rw [rhs, hcl]
            have : 0 ≤ ∑ k, M g k * (clip R (z t) k - 0) := Finset.sum_nonneg fun k _ =>
              mul_nonneg (hM g k) (by simpa using (clip_mem hR (z t) k).1)
            simpa using this
          have h2 : 0 ≤ ∑ k, M g k * (-z t g * max (-z t k) 0) := Finset.sum_nonneg fun k _ =>
            mul_nonneg (hM g k) (mul_nonneg h (le_max_right _ _))
          nlinarith)
      T (right_mem_Icc.2 hT) g
    linarith
  have up : ∀ t, 0 ≤ t → ∀ g, z t g ≤ w t g := by
    intro T hT g
    have := compare hM (κ := 2 * R) (v := fun t g => z t g - w t g)
      (v' := fun t g => rhs M c (clip R (z t)) g - w' t g) (T := T)
      (fun g => (zc T g).sub fun t _ => (hw t g).continuousAt.continuousWithinAt)
      (fun g t ht => (zd T t ht g).sub (hw t g))
      (fun g => by simpa [e0] using h1 g)
      (by
        intro t ht g
        rcases le_total (z t g - w t g) 0 with h | h
        · simp [max_eq_right h]
        · rw [max_eq_left h]
          have hs := hsup t ht.1.le g
          have b : ∀ k, clip R (z t) k - w t k ≤ max (z t k - w t k) 0 := by
            intro k
            have z0 := low t ht.1.le k
            have : clip R (z t) k ≤ z t k := by
              rw [clip]; exact max_le z0 (min_le_left _ _)
            exact (sub_le_sub_right this _).trans (le_max_left _ _)
          have bg : 0 ≤ clip R (z t) g - w t g := by
            have : w t g ≤ clip R (z t) g := by
              rw [clip]; exact (le_min (by linarith) (hwR t ht.1.le g).2).trans (le_max_right _ _)
            linarith
          have bg2 : clip R (z t) g - w t g ≤ z t g - w t g := by
            have := b g; rwa [max_eq_left h] at this
          have e : rhs M c (clip R (z t)) g - rhs M c (w t) g
              = ∑ k, M g k * ((clip R (z t) k - w t k) - (clip R (z t) g - w t g))
                + (clip R (z t) g - w t g) * (clip R (z t) g + w t g - c) := by
            have : ∑ k, M g k * ((clip R (z t) k - w t k) - (clip R (z t) g - w t g))
                = ∑ k, M g k * (clip R (z t) k - clip R (z t) g)
                  - ∑ k, M g k * (w t k - w t g) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
            rw [this, rhs, rhs]; ring
          have e1 : ∑ k, M g k * ((clip R (z t) k - w t k) - (clip R (z t) g - w t g))
              ≤ ∑ k, M g k * max (z t k - w t k) 0 := by
            apply Finset.sum_le_sum
            intro k _
            apply mul_le_mul_of_nonneg_left _ (hM g k)
            linarith [b k]
          have e2 : (clip R (z t) g - w t g) * (clip R (z t) g + w t g - c)
              ≤ (z t g - w t g) * (2 * R) := by
            have q1 := (clip_mem hR (z t) g).2
            have q2 := (hwR t ht.1.le g).2
            calc _ ≤ (clip R (z t) g - w t g) * (2 * R) :=
                  mul_le_mul_of_nonneg_left (by linarith) bg
              _ ≤ _ := mul_le_mul_of_nonneg_right bg2 (by positivity)
          have e3 : rhs M c (clip R (z t)) g - w' t g
              ≤ ∑ k, M g k * max (z t k - w t k) 0 + (z t g - w t g) * (2 * R) := by linarith
          have e4 := mul_le_mul_of_nonneg_left e3 h
          have e5 : ∑ k, M g k * ((z t g - w t g) * max (z t k - w t k) 0)
              = (z t g - w t g) * ∑ k, M g k * max (z t k - w t k) 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          rw [e5]
          linarith)
      T (right_mem_Icc.2 hT) g
    linarith
  refine ⟨z, e0, fun T g => ⟨zc T g, fun t ht => ?_⟩, fun t ht g => ⟨low t ht g, up t ht g⟩⟩
  have hcl : clip R (z t) = z t := by
    funext k
    exact clip_eq (low t ht.1.le k) ((up t ht.1.le k).trans (hwR t ht.1.le k).2)
  have := zd T t ht g
  rwa [hcl] at this

end BlowupThresholds.Flow
