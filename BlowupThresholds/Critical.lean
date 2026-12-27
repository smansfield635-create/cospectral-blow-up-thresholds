module

public import BlowupThresholds.Chain
public import BlowupThresholds.Flow

@[expose] public section

/-! Existence of the critical size (Lemma 6): comparison of two solutions, gluing, a lower bound for
all vertices, and the growth of the quotient of two ordered solutions. -/

open Set Real Filter Topology

namespace BlowupThresholds.Flow

variable {G : Type*} [Fintype G] {M : G → G → ℝ} {c : ℝ}

theorem rhs_sub (z y : G → ℝ) (g : G) : rhs M c z g - rhs M c y g
    = ∑ k, M g k * ((z k - y k) - (z g - y g)) + (z g - y g) * (z g + y g - c) := by
  have : ∑ k, M g k * ((z k - y k) - (z g - y g))
      = ∑ k, M g k * (z k - z g) - ∑ k, M g k * (y k - y g) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, rhs, rhs]; ring

theorem rhs_smul (a : ℝ) (z : G → ℝ) (g : G) :
    rhs M c (fun k => a * z k) g = a * rhs M c z g + a * (a - 1) * z g ^ 2 := by
  have : ∑ k, M g k * (a * z k - a * z g) = a * ∑ k, M g k * (z k - z g) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [rhs, rhs, this]; ring

/-- A subsolution that starts below a supersolution stays below it. -/
theorem comp (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {T : ℝ} {z z' y y' : ℝ → G → ℝ}
    (hzc : ∀ g, ContinuousOn (fun t => z t g) (Icc 0 T))
    (hzd : ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (z' t g) t)
    (hyc : ∀ g, ContinuousOn (fun t => y t g) (Icc 0 T))
    (hyd : ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => y t g) (y' t g) t)
    (hz : ∀ t ∈ Ioo 0 T, ∀ g, z' t g ≤ rhs M c (z t) g)
    (hy : ∀ t ∈ Ioo 0 T, ∀ g, rhs M c (y t) g ≤ y' t g)
    (h0 : ∀ g, z 0 g ≤ y 0 g) : ∀ t ∈ Icc 0 T, ∀ g, z t g ≤ y t g := by
  choose C hC using fun g => isCompact_Icc.exists_bound_of_continuousOn ((hzc g).add (hyc g))
  have hR : ∀ g, ∀ t ∈ Icc 0 T, z t g + y t g ≤ ∑ g, |C g| := fun g t ht =>
    (le_abs_self _).trans ((hC g t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun g => |C g|) (fun i _ => abs_nonneg _) (Finset.mem_univ g))))
  have := compare hM (κ := ∑ g, |C g|) (v := fun t g => z t g - y t g)
    (v' := fun t g => z' t g - y' t g) (T := T) (fun g => (hzc g).sub (hyc g))
    (fun g t ht => (hzd t ht g).sub (hyd t ht g)) (fun g => sub_nonpos.2 (h0 g))
    (by
      intro t ht g
      rcases le_total (z t g - y t g) 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]
        have e1 : z' t g - y' t g ≤ rhs M c (z t) g - rhs M c (y t) g :=
          sub_le_sub (hz t ht g) (hy t ht g)
        rw [rhs_sub] at e1
        have e2 : ∑ k, M g k * ((z t k - y t k) - (z t g - y t g))
            ≤ ∑ k, M g k * max (z t k - y t k) 0 := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (by linarith [le_max_left (z t k - y t k) 0]) (hM g k)
        have e3 : (z t g - y t g) * (z t g + y t g - c) ≤ (z t g - y t g) * ∑ g, |C g| :=
          mul_le_mul_of_nonneg_left (by linarith [hR g t (Ioo_subset_Icc_self ht)]) h
        have e4 := mul_le_mul_of_nonneg_left (e1.trans (add_le_add e2 e3)) h
        have e5 : ∑ k, M g k * ((z t g - y t g) * max (z t k - y t k) 0)
            = (z t g - y t g) * ∑ k, M g k * max (z t k - y t k) 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e5]; linarith)
  intro t ht g
  linarith [this t ht g]

theorem IsSol.mono {T S : ℝ} {z : ℝ → G → ℝ} (h : IsSol M c T z) (hS : S ≤ T) : IsSol M c S z :=
  fun g => ⟨(h g).1.mono (Icc_subset_Icc_right hS), fun t ht => (h g).2 t ⟨ht.1, ht.2.trans_le hS⟩⟩

theorem sol_le (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {T : ℝ} {z y : ℝ → G → ℝ}
    (hz : IsSol M c T z) (hy : IsSol M c T y) (h0 : ∀ g, z 0 g ≤ y 0 g) :
    ∀ t ∈ Icc 0 T, ∀ g, z t g ≤ y t g :=
  comp hM hc (fun g => (hz g).1) (fun t ht g => (hz g).2 t ht) (fun g => (hy g).1)
    (fun t ht g => (hy g).2 t ht) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) h0

/-- Solutions are unique. -/
theorem sol_unique (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {T : ℝ} {z y : ℝ → G → ℝ}
    (hz : IsSol M c T z) (hy : IsSol M c T y) (h0 : z 0 = y 0) : ∀ t ∈ Icc 0 T, z t = y t :=
  fun t ht => funext fun g => le_antisymm (sol_le hM hc hz hy (fun g => (congrFun h0 g).le) t ht g)
    (sol_le hM hc hy hz (fun g => (congrFun h0 g).ge) t ht g)

/-- Solutions on all bounded intervals give one solution for all times. -/
theorem glue (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {z₀ : G → ℝ}
    (h : ∀ T > 0, ∃ u : ℝ → G → ℝ, u 0 = z₀ ∧ IsSol M c T u) :
    ∃ u : ℝ → G → ℝ, u 0 = z₀ ∧ ∀ T, IsSol M c T u := by
  choose U hU0 hU using fun n : ℕ => h (n + 1) (by positivity)
  have key : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ n + 1 → U ⌈t⌉₊ t = U n t := by
    intro n t h0 h1
    have h2 : t ≤ (⌈t⌉₊ : ℝ) + 1 := (Nat.le_ceil t).trans (by linarith)
    exact sol_unique hM hc ((hU ⌈t⌉₊).mono h2) ((hU n).mono h1) (by rw [hU0, hU0]) t
      (right_mem_Icc.2 h0)
  refine ⟨fun t => U ⌈t⌉₊ t, by simpa using hU0 0, fun T g => ?_⟩
  have hT : T < (⌈T⌉₊ : ℝ) + 1 := (Nat.le_ceil T).trans_lt (by linarith)
  have hs := (hU ⌈T⌉₊).mono hT.le g
  refine ⟨hs.1.congr fun t ht => congrFun (key _ t ht.1 (ht.2.trans hT.le)) g, fun t ht => ?_⟩
  have h1 := hs.2 t ht
  show HasDerivAt _ (rhs M c (U ⌈t⌉₊ t) g) t
  rw [key ⌈T⌉₊ t ht.1.le (ht.2.trans hT).le]
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact congrFun (key _ s hs.1.le (hs.2.trans hT).le) g

theorem shift {z : ℝ → G → ℝ} (hz : ∀ T, IsSol M c T z) {s : ℝ} (hs : 0 ≤ s) :
    ∀ T, IsSol M c T fun t => z (s + t) := by
  intro T g
  refine ⟨(hz (s + T) g).1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t ht => ?_⟩
  exact ((hz (s + T) g).2 (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add s t

/-- A coordinate loses at most its share. -/
theorem rhs_lower (hM : ∀ g k, 0 ≤ M g k) {z : G → ℝ} (hz : ∀ g, 0 ≤ z g) (g : G) :
    z g ^ 2 - (c + ∑ k, M g k) * z g ≤ rhs M c z g := by
  have h1 : ∑ k, M g k * (z k - z g) = ∑ k, M g k * z k - (∑ k, M g k) * z g := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : 0 ≤ ∑ k, M g k * z k := Finset.sum_nonneg fun k _ => mul_nonneg (hM g k) (hz k)
  rw [rhs, h1]; linarith

/-- Lemma 5(b): a solution for all times is bounded. -/
theorem bounded (hM : ∀ g k, 0 ≤ M g k) (hc : 0 < c) {z : ℝ → G → ℝ}
    (hz : ∀ T, IsSol M c T z) (h0 : ∀ g, 0 ≤ z 0 g) {s : ℝ} (hs : 0 ≤ s) (g : G) :
    z s g ≤ c + ∑ k, M g k := by
  by_contra h
  push Not at h
  set l := c + ∑ k, M g k with hl
  have hS : 0 ≤ ∑ k, M g k := Finset.sum_nonneg fun k _ => hM g k
  have lp : 0 < l := by linarith
  have yp : 0 < z s g := lp.trans h
  have q : 0 < 1 - l / z s g := by rw [sub_pos, div_lt_one yp]; exact h
  have q1 : 1 - l / z s g ≤ 1 := by linarith [div_pos lp yp]
  set T := -log (1 - l / z s g) / l with hT
  have T0 : 0 ≤ T := div_nonneg (neg_nonneg.2 (log_nonpos q.le q1)) lp.le
  have hsh := shift hz hs T g
  have nn : ∀ t, 0 ≤ t → ∀ k, 0 ≤ z t k := fun t ht =>
    nonneg hM hc.le (hz t) h0 t (right_mem_Icc.2 ht)
  have hd : ∀ t ∈ Ioo 0 T, z (s + t) g ^ 2 - l * z (s + t) g ≤ rhs M c (z (s + t)) g := fun t ht =>
    rhs_lower hM (nn _ (by linarith [ht.1])) g
  have hp := Cascade.pos_of hsh.1 hsh.2 (by simpa using yp)
    (fun t ht => by have := hd t ht; nlinarith [sq_nonneg (z (s + t) g)])
  have := Cascade.blow_up lp T0 hsh.1 hsh.2 hp hd
  have e : -l * T = log (1 - l / z s g) := by rw [hT]; field_simp
  rw [e, exp_log q] at this
  simp at this

/-- The solution of the cut-off equation stays nonnegative. -/
theorem clip_nonneg (hM : ∀ g k, 0 ≤ M g k) {R : ℝ} (hR : 0 ≤ R) {z₀ : G → ℝ} (h0 : ∀ g, 0 ≤ z₀ g)
    {z : ℝ → G → ℝ} (e0 : z 0 = z₀) (zc : ∀ T g, ContinuousOn (fun t => z t g) (Icc 0 T))
    (zd : ∀ T, ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (rhs M c (clip R (z t)) g) t) :
    ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g := by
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

/-- On `[0,T]` the solution of the cut-off equation stays below a supersolution with values in `[0,R]`. -/
theorem clip_le (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {R T : ℝ} (hR : 0 ≤ R) {z₀ : G → ℝ}
    {z w w' : ℝ → G → ℝ} (e0 : z 0 = z₀) (low : ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g)
    (zc : ∀ T g, ContinuousOn (fun t => z t g) (Icc 0 T))
    (zd : ∀ T, ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (rhs M c (clip R (z t)) g) t)
    (hwc : ∀ g, ContinuousOn (fun t => w t g) (Icc 0 T))
    (hw : ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => w t g) (w' t g) t)
    (hsup : ∀ t ∈ Ioo 0 T, ∀ g, rhs M c (w t) g ≤ w' t g)
    (hwR : ∀ t ∈ Ioo 0 T, ∀ g, 0 ≤ w t g ∧ w t g ≤ R) (h1 : ∀ g, z₀ g ≤ w 0 g) :
    ∀ t ∈ Icc 0 T, ∀ g, z t g ≤ w t g := by
  intro τ hτ g
  have := compare hM (κ := 2 * R) (v := fun t g => z t g - w t g)
    (v' := fun t g => rhs M c (clip R (z t)) g - w' t g) (T := T)
    (fun g => (zc T g).sub (hwc g))
    (fun g t ht => (zd T t ht g).sub (hw t ht g))
    (fun g => by simpa [e0] using h1 g)
    (by
      intro t ht g
      rcases le_total (z t g - w t g) 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]
        have hs := hsup t ht g
        have b : ∀ k, clip R (z t) k - w t k ≤ max (z t k - w t k) 0 := by
          intro k
          have z0 := low t ht.1.le k
          have : clip R (z t) k ≤ z t k := by
            rw [clip]; exact max_le z0 (min_le_left _ _)
          exact (sub_le_sub_right this _).trans (le_max_left _ _)
        have bg : 0 ≤ clip R (z t) g - w t g := by
          have : w t g ≤ clip R (z t) g := by
            rw [clip]; exact (le_min (by linarith) (hwR t ht g).2).trans (le_max_right _ _)
          linarith
        have bg2 : clip R (z t) g - w t g ≤ z t g - w t g := by
          have := b g; rwa [max_eq_left h] at this
        have e1 : ∑ k, M g k * ((clip R (z t) k - w t k) - (clip R (z t) g - w t g))
            ≤ ∑ k, M g k * max (z t k - w t k) 0 := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (hM g k)
          linarith [b k]
        have e2 : (clip R (z t) g - w t g) * (clip R (z t) g + w t g - c)
            ≤ (z t g - w t g) * (2 * R) := by
          have q1 := (clip_mem hR (z t) g).2
          have q2 := (hwR t ht g).2
          calc _ ≤ (clip R (z t) g - w t g) * (2 * R) :=
                mul_le_mul_of_nonneg_left (by linarith) bg
            _ ≤ _ := mul_le_mul_of_nonneg_right bg2 (by positivity)
        have e3 : rhs M c (clip R (z t)) g - w' t g
            ≤ ∑ k, M g k * max (z t k - w t k) 0 + (z t g - w t g) * (2 * R) := by
          have := rhs_sub (M := M) (c := c) (clip R (z t)) (w t) g
          linarith
        have e4 := mul_le_mul_of_nonneg_left e3 h
        have e5 : ∑ k, M g k * ((z t g - w t g) * max (z t k - w t k) 0)
            = (z t g - w t g) * ∑ k, M g k * max (z t k - w t k) 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e5]
        linarith)
    τ hτ g
  linarith

/-- Below a bounded global supersolution there is a global solution. As `survive`, but the
supersolution is only required to be differentiable at positive times. -/
theorem survive' (hM : ∀ g k, 0 ≤ M g k) {R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    {w w' : ℝ → G → ℝ} (hwc : ∀ T g, ContinuousOn (fun t => w t g) (Icc 0 T))
    (hw : ∀ t, 0 < t → ∀ g, HasDerivAt (fun t => w t g) (w' t g) t)
    (hsup : ∀ t, 0 < t → ∀ g, rhs M c (w t) g ≤ w' t g)
    (hwR : ∀ t, 0 ≤ t → ∀ g, 0 ≤ w t g ∧ w t g ≤ R)
    {z₀ : G → ℝ} (h0 : ∀ g, 0 ≤ z₀ g) (h1 : ∀ g, z₀ g ≤ w 0 g) :
    ∃ z : ℝ → G → ℝ, z 0 = z₀ ∧ (∀ T, IsSol M c T z) ∧
      ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g ∧ z t g ≤ w t g := by
  obtain ⟨z, e0, hz⟩ := clip_global hM hc hR z₀
  have zc : ∀ T g, ContinuousOn (fun t => z t g) (Icc 0 T) := fun T g =>
    (continuous_apply g).comp_continuousOn (hz T).1
  have zd : ∀ T, ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (rhs M c (clip R (z t)) g) t :=
    fun T t ht g => hasDerivAt_pi.1 ((hz T).2 t ht) g
  have low := clip_nonneg hM hR h0 e0 zc zd
  have up : ∀ t, 0 ≤ t → ∀ g, z t g ≤ w t g := fun T hT => clip_le hM hc hR e0 low zc zd (hwc T)
    (fun t ht => hw t ht.1) (fun t ht => hsup t ht.1) (fun t ht => hwR t ht.1.le) h1 T
    (right_mem_Icc.2 hT)
  refine ⟨z, e0, fun T g => ⟨zc T g, fun t ht => ?_⟩, fun t ht g => ⟨low t ht g, up t ht g⟩⟩
  have hcl : clip R (z t) = z t := by
    funext k
    exact clip_eq (low t ht.1.le k) ((up t ht.1.le k).trans (hwR t ht.1.le k).2)
  have := zd T t ht g
  rwa [hcl] at this

/-- Below a global solution there is a global solution. -/
theorem below (hM : ∀ g k, 0 ≤ M g k) (hc : 0 < c) {w : ℝ → G → ℝ} (hw : ∀ T, IsSol M c T w)
    {z₀ : G → ℝ} (h0 : ∀ g, 0 ≤ z₀ g) (h1 : ∀ g, z₀ g ≤ w 0 g) :
    ∃ z : ℝ → G → ℝ, z 0 = z₀ ∧ (∀ T, IsSol M c T z) ∧
      ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g ∧ z t g ≤ w t g := by
  have w0 : ∀ g, 0 ≤ w 0 g := fun g => (h0 g).trans (h1 g)
  have hS : ∀ g, 0 ≤ ∑ k, M g k := fun g => Finset.sum_nonneg fun k _ => hM g k
  refine survive' hM (R := c + ∑ g, ∑ k, M g k) hc.le
    (add_nonneg hc.le (Finset.sum_nonneg fun g _ => hS g))
    (w' := fun t => rhs M c (w t)) (fun T g => (hw T g).1)
    (fun t ht g => (hw (t + 1) g).2 t ⟨ht, by linarith⟩) (fun _ _ _ => le_rfl)
    (fun t ht g => ⟨nonneg hM hc.le (hw t) w0 t (right_mem_Icc.2 ht) g, ?_⟩) h0 h1
  exact (bounded hM hc hw w0 ht g).trans (add_le_add_right
    (Finset.single_le_sum (f := fun g => ∑ k, M g k) (fun i _ => hS i) (Finset.mem_univ g)) c)

/-- Lemma 5(a): what is everywhere below `c` dies out. -/
theorem dies_of_lt (hM : ∀ g k, 0 ≤ M g k) (hc : 0 < c) {m : ℝ} (hm : 0 ≤ m) (hmc : m < c)
    {z₀ : G → ℝ} (h0 : ∀ g, 0 ≤ z₀ g) (h1 : ∀ g, z₀ g ≤ m) :
    ∃ z : ℝ → G → ℝ, z 0 = z₀ ∧ (∀ T, IsSol M c T z) ∧
      ∀ g, Tendsto (fun t => z t g) atTop (𝓝 0) := by
  have hexp : ∀ t : ℝ, HasDerivAt (fun t => m * exp (-(c - m) * t))
      (m * (exp (-(c - m) * t) * -(c - m))) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul (-(c - m))).exp).const_mul m
  have he : ∀ t : ℝ, 0 ≤ t → exp (-(c - m) * t) ≤ 1 := fun t ht =>
    exp_le_one_iff.2 (by nlinarith)
  obtain ⟨z, e0, e1, e2⟩ := survive' hM (R := m) (c := c) (z₀ := z₀) hc.le hm
    (w := fun t _ => m * exp (-(c - m) * t))
    (w' := fun t _ => m * (exp (-(c - m) * t) * -(c - m)))
    (fun T g t _ => (hexp t).continuousAt.continuousWithinAt) (fun t _ _ => hexp t)
    (fun t ht g => by
      have p := exp_pos (-(c - m) * t)
      have := mul_nonneg (mul_nonneg (mul_nonneg hm hm) p.le) (sub_nonneg.2 (he t ht.le))
      simp only [rhs, sub_self, mul_zero, Finset.sum_const_zero]
      nlinarith)
    (fun t ht g => ⟨mul_nonneg hm (exp_pos _).le, mul_le_of_le_one_right hm (he t ht)⟩)
    h0 (fun g => by simpa using h1 g)
  refine ⟨z, e0, e1, fun g => ?_⟩
  have l0 : Tendsto (fun t : ℝ => exp (-(c - m) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have l1 : Tendsto (fun t : ℝ => m * exp (-(c - m) * t)) atTop (𝓝 0) := by
    simpa using l0.const_mul m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l1
    (eventually_atTop.2 ⟨0, fun t ht => (e2 t ht g).1⟩)
    (eventually_atTop.2 ⟨0, fun t ht => (e2 t ht g).2⟩)

/-- `z' ≥ s - l z` with `s ≥ 0` gives `z(T) ≥ e^{-l T} (z(0) + s T)`. -/
theorem lin_lower {z z' : ℝ → ℝ} {l s T : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s) (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hz : ∀ t ∈ Ioo 0 T, s - l * z t ≤ z' t) : exp (-l * T) * (z 0 + s * T) ≤ z T := by
  have hexp : ∀ t, HasDerivAt (fun t => exp (l * t)) (exp (l * t) * l) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul l).exp
  have mono : MonotoneOn (fun t => exp (l * t) * z t - s * t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => exp (l * t) * l * z t + exp (l * t) * z' t - s * 1)
    · exact (ContinuousOn.mul (by fun_prop) hc).sub (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      exact (((hexp t).mul (hd t ht)).sub ((hasDerivAt_id t).const_mul s)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : s ≤ l * z t + z' t := by linarith [hz t ht]
      have h2 : 1 ≤ exp (l * t) := one_le_exp (mul_nonneg hl ht.1.le)
      nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos (l * t)).le]
  have h := mono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, exp_zero, one_mul, sub_zero] at h
  have e : exp (-l * T) * exp (l * T) = 1 := by rw [← exp_add]; simp
  calc _ ≤ exp (-l * T) * (exp (l * T) * z T) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = z T := by rw [← mul_assoc, e, one_mul]

/-- A vertex passes a fixed share on to a vertex it is connected with, in any given time. -/
theorem harnack (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {x y : G}
    (h : Relation.ReflTransGen (fun x y => 0 < M y x) x y) : ∀ τ > 0, ∃ ε > 0,
      ∀ z : ℝ → G → ℝ, (∀ T, IsSol M c T z) → (∀ g, 0 ≤ z 0 g) → ε * z 0 x ≤ z τ y := by
  have hS : ∀ g, 0 ≤ c + ∑ k, M g k := fun g =>
    add_nonneg hc (Finset.sum_nonneg fun k _ => hM g k)
  have keep : ∀ (z : ℝ → G → ℝ), (∀ T, IsSol M c T z) → (∀ g, 0 ≤ z 0 g) → ∀ t, 0 ≤ t → ∀ g,
      exp (-(c + ∑ k, M g k) * t) * z 0 g ≤ z t g := by
    intro z hz h0 t ht g
    have := lin_lower (hS g) le_rfl ht (hz t g).1 (hz t g).2 (fun s hs => by
      have := rhs_lower (c := c) hM (nonneg hM hc (hz t) h0 s (Ioo_subset_Icc_self hs)) g
      nlinarith [sq_nonneg (z s g)])
    simpa using this
  induction h with
  | refl => exact fun τ hτ => ⟨_, exp_pos _, fun z hz h0 => keep z hz h0 τ hτ.le x⟩
  | @tail y y' _ hy ih =>
    intro τ hτ
    obtain ⟨ε, hε, H⟩ := ih (τ / 2) (by positivity)
    set l := c + ∑ k, M y k
    set l' := c + ∑ k, M y' k with hl'
    refine ⟨exp (-l' * (τ / 2)) * (M y' y * exp (-l * (τ / 2)) * ε * (τ / 2)), by positivity, ?_⟩
    intro z hz h0
    have n1 := nonneg hM hc (hz (τ / 2)) h0 (τ / 2) (right_mem_Icc.2 (by positivity))
    have hz2 := shift hz (s := τ / 2) (by positivity)
    have n2 : ∀ g, 0 ≤ (fun t => z (τ / 2 + t)) 0 g := by simpa using n1
    have hy0 : ε * z 0 x ≤ z (τ / 2) y := H z hz h0
    have e0 : 0 ≤ ε * z 0 x := mul_nonneg hε.le (h0 x)
    have := lin_lower (s := M y' y * (exp (-l * (τ / 2)) * (ε * z 0 x))) (hS y')
      (mul_nonneg hy.le (mul_nonneg (exp_pos _).le e0)) (T := τ / 2)
      (by positivity) (hz2 _ y').1 (hz2 _ y').2 (fun t ht => by
        have nt := nonneg hM hc (hz2 t) n2 t (right_mem_Icc.2 ht.1.le)
        have a1 : exp (-l * (τ / 2)) * (ε * z 0 x) ≤ z (τ / 2 + t) y := by
          have k1 := keep _ hz2 n2 t ht.1.le y
          simp only [add_zero] at k1
          refine le_trans ?_ k1
          exact mul_le_mul (exp_le_exp.2 (by nlinarith [hS y, ht.2])) hy0 e0 (exp_pos _).le
        have a2 : M y' y * z (τ / 2 + t) y ≤ ∑ k, M y' k * z (τ / 2 + t) k :=
          Finset.single_le_sum (f := fun k => M y' k * z (τ / 2 + t) k)
            (fun k _ => mul_nonneg (hM y' k) (nt k)) (Finset.mem_univ y)
        have a3 : ∑ k, M y' k * (z (τ / 2 + t) k - z (τ / 2 + t) y')
            = ∑ k, M y' k * z (τ / 2 + t) k - (∑ k, M y' k) * z (τ / 2 + t) y' := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have a4 := mul_le_mul_of_nonneg_left a1 hy.le
        show _ ≤ rhs M c (z (τ / 2 + t)) y'
        rw [rhs, a3]
        nlinarith [sq_nonneg (z (τ / 2 + t) y')])
    simp only [add_zero, add_halves] at this
    refine le_trans ?_ this
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have := n1 y'
    nlinarith

/-- If a solution never falls below `c` everywhere, no solution with larger data in the ratio `q > 1`
exists for all times. -/
theorem no_larger [Nonempty G] (hM : ∀ g k, 0 ≤ M g k) (hc : 0 < c)
    (con : ∀ x y, Relation.ReflTransGen (fun x y => 0 < M y x) x y) {z u : ℝ → G → ℝ} {q : ℝ}
    (hz : ∀ T, IsSol M c T z) (z0 : ∀ g, 0 ≤ z 0 g) (hbig : ∀ t, 0 ≤ t → ∃ g, c ≤ z t g)
    (hu : ∀ T, IsSol M c T u) (hq : 1 < q) (h0 : ∀ g, q * z 0 g ≤ u 0 g) : False := by
  have hq0 : 0 ≤ q := by linarith
  have nz : ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g := fun t ht => nonneg hM hc.le (hz t) z0 t (right_mem_Icc.2 ht)
  have u0 : ∀ g, 0 ≤ u 0 g := fun g => (mul_nonneg hq0 (z0 g)).trans (h0 g)
  -- a uniform lower bound from time 1 on
  obtain ⟨δ, hδ, hlow⟩ : ∃ δ > 0, ∀ t, 0 ≤ t → ∀ g, δ ≤ z (1 + t) g := by
    choose ε hε H using fun p : G × G => harnack hM hc.le (con p.1 p.2) 1 one_pos
    obtain ⟨p, hp⟩ := Finite.exists_min ε
    refine ⟨ε p * c, mul_pos (hε p) hc, fun t ht g => ?_⟩
    obtain ⟨x, hx⟩ := hbig t ht
    have := H (x, g) (fun s => z (t + s)) (shift hz ht) (by simpa using nz t ht)
    simp only [add_zero] at this
    rw [add_comm]
    calc ε p * c ≤ ε (x, g) * z t x := mul_le_mul (hp _) hx hc.le (hε _).le
      _ ≤ _ := this
  -- the multiple `q z` stays below `u`
  have first : ∀ g, q * z 1 g ≤ u 1 g := by
    refine comp hM hc.le (T := 1) (z := fun t g => q * z t g) (z' := fun t g => q * rhs M c (z t) g)
      (fun g => (hz 1 g).1.const_mul q |>.congr fun _ _ => rfl)
      (fun t ht g => ((hz 1 g).2 t ht).const_mul q)
      (fun g => (hu 1 g).1) (fun t ht g => (hu 1 g).2 t ht) (fun t _ g => ?_) (fun _ _ _ => le_rfl)
      h0 1 (right_mem_Icc.2 zero_le_one)
    rw [rhs_smul]
    have : 0 ≤ q * (q - 1) * z t g ^ 2 := mul_nonneg (mul_nonneg hq0 (by linarith)) (sq_nonneg _)
    linarith
  -- the factor grows without bound
  set k := q * (q - 1) * δ with hk
  have k0 : 0 < k := mul_pos (mul_pos (by linarith) (by linarith)) hδ
  have hz1 := shift hz (s := 1) zero_le_one
  have hu1 := shift hu (s := 1) zero_le_one
  have fd : ∀ t : ℝ, HasDerivAt (fun t => q + k * t) k t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul k).const_add q
  obtain ⟨g⟩ := ‹Nonempty G›
  have grow : ∀ T, 0 ≤ T → (q + k * T) * δ ≤ u (1 + T) g := by
    intro T hT
    have := comp hM hc.le (T := T) (z := fun t g => (q + k * t) * z (1 + t) g)
      (z' := fun t g => k * z (1 + t) g + (q + k * t) * rhs M c (z (1 + t)) g)
      (y := fun t => u (1 + t)) (y' := fun t => rhs M c (u (1 + t)))
      (fun g => ContinuousOn.mul (by fun_prop) (hz1 T g).1)
      (fun t ht g => (fd t).mul ((hz1 T g).2 t ht))
      (fun g => (hu1 T g).1) (fun t ht g => (hu1 T g).2 t ht) (fun t ht g => ?_)
      (fun _ _ _ => le_rfl) (by simpa using first) T (right_mem_Icc.2 hT) g
    · refine le_trans (mul_le_mul_of_nonneg_left (hlow T hT g) (by positivity)) this
    · rw [rhs_smul]
      have l1 := hlow t ht.1.le g
      have p : 0 ≤ k * t := mul_nonneg k0.le ht.1.le
      have l2 : k ≤ (q + k * t) * (q + k * t - 1) * z (1 + t) g := by
        rw [hk]
        refine mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
          l1 hδ.le (mul_nonneg (by linarith) (by linarith))
      have := mul_le_mul_of_nonneg_right l2 (hδ.le.trans l1)
      nlinarith
  set N := c + ∑ k, M g k
  have N0 : 0 ≤ N := add_nonneg hc.le (Finset.sum_nonneg fun k _ => hM g k)
  have h1 := grow (N / (k * δ)) (by positivity)
  have h2 := bounded hM hc hu u0 (s := 1 + N / (k * δ)) (by positivity) g
  have h3 : (q + k * (N / (k * δ))) * δ = q * δ + N := by field_simp
  have : 0 < q * δ := mul_pos (by linarith) hδ
  linarith

/-- **Lemma 6.** There is a critical size, and it lies between `c` and `c + ∑ M v`. -/
theorem critical [DecidableEq G] (hM : ∀ g k, 0 ≤ M g k) (hc : 0 < c)
    (con : ∀ x y, Relation.ReflTransGen (fun x y => 0 < M y x) x y) (v : G) :
    ∃ θ : ℝ, c ≤ θ ∧ θ ≤ c + ∑ k, M v k ∧
      (∀ a, 0 ≤ a → a < θ → ∃ u : ℝ → G → ℝ, u 0 = Pi.single v a ∧ (∀ T, IsSol M c T u) ∧
        ∀ x, Tendsto (fun t => u t x) atTop (𝓝 0)) ∧
      ∀ a, θ < a → ∃ T > 0, ¬ ∃ u : ℝ → G → ℝ, u 0 = Pi.single v a ∧ IsSol M c T u := by
  have : Nonempty G := ⟨v⟩
  have sn : ∀ {a : ℝ}, 0 ≤ a → ∀ g, 0 ≤ (Pi.single v a : G → ℝ) g := by
    intro a ha g
    rcases eq_or_ne g v with rfl | h <;> simp [*]
  have sm : ∀ {a b : ℝ}, a ≤ b → ∀ g, (Pi.single v a : G → ℝ) g ≤ (Pi.single v b : G → ℝ) g := by
    intro a b hab g
    rcases eq_or_ne g v with rfl | h <;> simp [*]
  have sb : ∀ {a : ℝ}, 0 ≤ a → ∀ g, (Pi.single v a : G → ℝ) g ≤ a := by
    intro a ha g
    rcases eq_or_ne g v with rfl | h <;> simp [*]
  set S : Set ℝ := {a | 0 ≤ a ∧ ∃ u : ℝ → G → ℝ, u 0 = Pi.single v a ∧ (∀ T, IsSol M c T u) ∧
        ∀ x, Tendsto (fun t => u t x) atTop (𝓝 0)} with hS
  have small : ∀ a, 0 ≤ a → a < c → a ∈ S := fun a h0 h1 =>
    ⟨h0, dies_of_lt hM hc h0 h1 (sn h0) (sb h0)⟩
  have ub : ∀ a ∈ S, a ≤ c + ∑ k, M v k := by
    rintro a ⟨h0, u, u0, hu, _⟩
    have := bounded hM hc hu (by rw [u0]; exact sn h0) le_rfl v
    rwa [u0, Pi.single_eq_same] at this
  have bdd : BddAbove S := ⟨_, ub⟩
  have ne : S.Nonempty := ⟨0, small 0 le_rfl hc⟩
  have cle : c ≤ sSup S := by
    refine le_of_forall_lt fun a ha => ?_
    have h1 : max a 0 < c := max_lt ha hc
    have h2 := le_csSup bdd (small ((max a 0 + c) / 2)
      (by linarith [le_max_right a 0]) (by linarith))
    linarith [le_max_left a 0]
  refine ⟨sSup S, cle, csSup_le ne ub, ?_, ?_⟩
  · intro a h0 h1
    obtain ⟨b, ⟨_, w, w0, hw, wt⟩, hab⟩ := exists_lt_of_lt_csSup ne h1
    obtain ⟨z, z0, hz, hb⟩ := below hM hc hw (sn h0) (by rw [w0]; exact sm hab.le)
    exact ⟨z, z0, hz, fun g => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (wt g)
      (eventually_atTop.2 ⟨0, fun t ht => (hb t ht g).1⟩)
      (eventually_atTop.2 ⟨0, fun t ht => (hb t ht g).2⟩)⟩
  · intro a ha
    by_contra hno
    push Not at hno
    obtain ⟨u, u0, hu⟩ := glue hM hc.le hno
    set a₁ := (sSup S + a) / 2 with ha₁
    have l1 : sSup S < a₁ := by linarith
    have l2 : a₁ < a := by linarith
    have p1 : 0 < a₁ := by linarith
    obtain ⟨z, z0, hz, _⟩ := below hM hc hu (sn p1.le) (by rw [u0]; exact sm l2.le)
    have nz : ∀ t, 0 ≤ t → ∀ g, 0 ≤ z t g := fun t ht =>
      nonneg hM hc.le (hz t) (by rw [z0]; exact sn p1.le) t (right_mem_Icc.2 ht)
    refine no_larger hM hc con (q := a / a₁) hz (nz 0 le_rfl) ?_ hu
      ((one_lt_div p1).2 l2) ?_
    · intro t ht
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx⟩ := Finite.exists_max (z t)
      obtain ⟨y, y0, hy, yt⟩ := dies_of_lt hM hc (nz t ht x) (hlt x) (nz t ht) hx
      have mem : a₁ ∈ S := by
        refine ⟨p1.le, z, z0, hz, fun g => ?_⟩
        have e : ∀ s, 0 ≤ s → z (t + s) = y s := fun s hs =>
          sol_unique hM hc.le (shift hz ht s) (hy s) (by simp [y0]) s (right_mem_Icc.2 hs)
        have t1 : Tendsto (fun s => z (t + s) g) atTop (𝓝 0) :=
          (yt g).congr' (eventually_atTop.2 ⟨0, fun s hs => by simp only [e s hs]⟩)
        have t2 := t1.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
        refine t2.congr fun s => ?_
        simp only [Function.comp, id]
        congr 1; ring
      exact absurd (le_csSup bdd mem) (not_le.2 l1)
    · intro g
      rw [z0, u0]
      rcases eq_or_ne g v with rfl | h
      · simp [p1.ne']
      · simp [h]

/-- While the solution of the cut-off equation is at most `R`, it solves the equation, and a little longer. -/
theorem extend (hM : ∀ g k, 0 ≤ M g k) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) {z₀ : G → ℝ}
    (h0 : ∀ g, 0 ≤ z₀ g) {z : ℝ → G → ℝ} (e0 : z 0 = z₀)
    (zc : ∀ T g, ContinuousOn (fun t => z t g) (Icc 0 T))
    (zd : ∀ T, ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (rhs M c (clip (R + 1) (z t)) g) t)
    (hz : ∀ t ∈ Icc 0 T, ∀ g, z t g ≤ R) : ∃ T' > T, IsSol M c T' z := by
  have low := clip_nonneg hM (by linarith : (0 : ℝ) ≤ R + 1) h0 e0 zc zd
  have ev : ∀ᶠ t in 𝓝[Icc 0 (T + 1)] T, ∀ g, z t g < R + 1 := by
    rw [eventually_all]
    intro g
    exact (zc (T + 1) g T ⟨hT, by linarith⟩).eventually_lt_const (by linarith [hz T ⟨hT, le_rfl⟩ g])
  obtain ⟨ε, hε, H⟩ := Metric.mem_nhdsWithin_iff.1 ev
  set T' := T + min (ε / 2) 1 with hT'
  have p : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
  have q1 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have q2 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  refine ⟨T', by linarith, fun g => ⟨zc T' g, fun t ht => ?_⟩⟩
  have hb : ∀ g, z t g ≤ R + 1 := by
    intro g
    rcases le_total t T with h | h
    · linarith [hz t ⟨ht.1.le, h⟩ g]
    · have m : t ∈ Metric.ball T ε ∩ Icc 0 (T + 1) := by
        refine ⟨?_, ht.1.le, by linarith [ht.2]⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [ht.2]
      exact (H m g).le
  have hcl : clip (R + 1) (z t) = z t := funext fun k => clip_eq (low t ht.1.le k) (hb k)
  have := zd T' t ht g
  rwa [hcl] at this

/-- There is no solution up to some time exactly if there is a solution up to some time that is unbounded. -/
theorem blow_iff (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {z₀ : G → ℝ} (h0 : ∀ g, 0 ≤ z₀ g) :
    (∃ T > 0, ¬ ∃ u : ℝ → G → ℝ, u 0 = z₀ ∧ IsSol M c T u) ↔
    ∃ T > 0, ∃ u : ℝ → G → ℝ, u 0 = z₀ ∧ (∀ S < T, IsSol M c S u) ∧
      ∀ R, ∃ t, 0 ≤ t ∧ t < T ∧ ∃ g, R < u t g := by
  constructor
  · rintro ⟨T₁, hT₁, hno⟩
    set A : Set ℝ := {T | 0 < T ∧ ¬ ∃ u : ℝ → G → ℝ, u 0 = z₀ ∧ IsSol M c T u} with hA
    have ne : A.Nonempty := ⟨T₁, hT₁, hno⟩
    have bdd : BddBelow A := ⟨0, fun T hT => hT.1.le⟩
    have ge : ∀ T' (z : ℝ → G → ℝ), z 0 = z₀ → IsSol M c T' z → T' ≤ sInf A := by
      intro T' z e0 hz
      refine le_csInf ne fun T hT => ?_
      by_contra h
      exact hT.2 ⟨z, e0, hz.mono (not_le.1 h).le⟩
    set T := sInf A with hTdef
    have clipsol : ∀ R : ℝ, 0 ≤ R → ∃ z : ℝ → G → ℝ, z 0 = z₀ ∧
        (∀ T g, ContinuousOn (fun t => z t g) (Icc 0 T)) ∧
        ∀ T, ∀ t ∈ Ioo 0 T, ∀ g, HasDerivAt (fun t => z t g) (rhs M c (clip R (z t)) g) t := by
      intro R hR
      obtain ⟨z, e0, hz⟩ := clip_global hM hc hR z₀
      exact ⟨z, e0, fun T g => (continuous_apply g).comp_continuousOn (hz T).1,
        fun T t ht g => hasDerivAt_pi.1 ((hz T).2 t ht) g⟩
    have T0 : 0 < T := by
      have R0 : 0 ≤ ∑ g, z₀ g := Finset.sum_nonneg fun g _ => h0 g
      obtain ⟨z, e0, zc, zd⟩ := clipsol (∑ g, z₀ g + 1) (by linarith)
      obtain ⟨T', hT', hz⟩ := extend hM R0 le_rfl h0 e0 zc zd (by
        intro t ht g
        have : t = 0 := le_antisymm ht.2 ht.1
        rw [this, e0]
        exact Finset.single_le_sum (f := z₀) (fun g _ => h0 g) (Finset.mem_univ g))
      exact hT'.trans_le (ge T' z e0 hz)
    have ex : ∀ S, S < T → ∃ u : ℝ → G → ℝ, u 0 = z₀ ∧ IsSol M c S u := by
      intro S hS
      have hm : max S (T / 2) < T := max_lt hS (by linarith)
      by_contra h
      have : max S (T / 2) ∈ A := by
        refine ⟨lt_max_of_lt_right (by linarith), ?_⟩
        rintro ⟨u, u0, hu⟩
        exact h ⟨u, u0, hu.mono (le_max_left _ _)⟩
      exact absurd (csInf_le bdd this) (not_le.2 hm)
    choose! U hU0 hU using ex
    have key : ∀ S t, 0 ≤ t → t ≤ S → S < T → U ((t + T) / 2) t = U S t := by
      intro S t h1 h2 h3
      have h4 : (t + T) / 2 < T := by linarith
      exact sol_unique hM hc ((hU _ h4).mono (by linarith)) ((hU S h3).mono h2)
        (by rw [hU0 _ h4, hU0 S h3]) t (right_mem_Icc.2 h1)
    set u : ℝ → G → ℝ := fun t => U ((t + T) / 2) t with hu
    have hsol : ∀ S < T, IsSol M c S u := by
      intro S hS g
      have hs := hU S hS g
      refine ⟨hs.1.congr fun t ht => congrFun (key S t ht.1 ht.2 hS) g, fun t ht => ?_⟩
      have h1 := hs.2 t ht
      rw [← key S t ht.1.le ht.2.le hS] at h1
      apply h1.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact congrFun (key S s hs.1.le hs.2.le hS) g
    have u0 : u 0 = z₀ := hU0 _ (by linarith)
    refine ⟨T, T0, u, u0, hsol, ?_⟩
    by_contra hb
    push Not at hb
    obtain ⟨R, hR⟩ := hb
    have R0 : 0 ≤ max R 0 := le_max_right _ _
    obtain ⟨z, e0, zc, zd⟩ := clipsol (max R 0 + 1) (by linarith)
    have low := clip_nonneg hM (by linarith : (0 : ℝ) ≤ max R 0 + 1) h0 e0 zc zd
    have hlt : ∀ t, 0 ≤ t → t < T → ∀ g, z t g ≤ max R 0 := by
      intro t h1 h2 g
      have hs := hsol t h2
      have nn := nonneg hM hc hs (by rw [u0]; exact h0)
      have := clip_le hM hc (by linarith : (0 : ℝ) ≤ max R 0 + 1) e0 low zc zd (T := t) (w := u)
        (w' := fun t => rhs M c (u t)) (fun g => (hs g).1) (fun s h g => (hs g).2 s h)
        (fun _ _ _ => le_rfl)
        (fun s h g => ⟨nn s (Ioo_subset_Icc_self h) g, by
          linarith [hR s h.1.le (h.2.trans h2) g, le_max_left R 0]⟩)
        (fun g => by rw [u0]) t (right_mem_Icc.2 h1) g
      exact this.trans ((hR t h1 h2 g).trans (le_max_left _ _))
    obtain ⟨T', hT', hz⟩ := extend hM R0 T0.le h0 e0 zc zd (by
      intro t ht g
      rcases ht.2.lt_or_eq with h | rfl
      · exact hlt t ht.1 h g
      · have c1 : Tendsto (fun s => z s g) (𝓝[Ico 0 T] T) (𝓝 (z T g)) :=
          (zc T g T (right_mem_Icc.2 T0.le)).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
        have : (𝓝[Ico 0 T] T).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT T0]; infer_instance
        exact le_of_tendsto c1 (eventually_mem_nhdsWithin.mono fun s hs => hlt s hs.1 hs.2 g))
    exact absurd (ge T' z e0 hz) (not_le.2 hT')
  · rintro ⟨T, T0, u, u0, hu, hb⟩
    refine ⟨T, T0, ?_⟩
    rintro ⟨y, y0, hy⟩
    choose C hC using fun g => isCompact_Icc.exists_bound_of_continuousOn (hy g).1
    obtain ⟨t, h1, h2, g, h3⟩ := hb (∑ g, |C g|)
    have e := sol_unique hM hc (hu t h2) (hy.mono h2.le) (by rw [u0, y0]) t (right_mem_Icc.2 h1)
    rw [e] at h3
    have := (le_abs_self _).trans ((hC g t ⟨h1, h2.le⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun g => |C g|) (fun i _ => abs_nonneg _) (Finset.mem_univ g))))
    linarith

/-- A coordinate that has reached the level `c + ∑ M g` never falls again. -/
theorem stays (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {S : ℝ} {u : ℝ → G → ℝ} (hu : IsSol M c S u)
    (h0 : ∀ g, 0 ≤ u 0 g) (g : G) {t : ℝ} (ht : 0 ≤ t) (hl : c + ∑ k, M g k ≤ u t g) :
    ∀ s ∈ Icc t S, u t g ≤ u s g := by
  intro s hs
  set l := c + ∑ k, M g k with hl'
  have l0 : 0 ≤ l := add_nonneg hc (Finset.sum_nonneg fun k _ => hM g k)
  have := gron (T := S - t) (f := fun r => u t g - u (t + r) g) (f' := fun r => -rhs M c (u (t + r)) g)
    (K := l)
    (continuousOn_const.sub ((hu g).1.comp (by fun_prop)
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    (fun r hr => (((hu g).2 (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).comp_const_add t r).const_sub _)
    (fun r hr => by
      have := rhs_lower (c := c) hM
        (nonneg hM hc hu h0 (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩) g
      nlinarith [sq_nonneg (u (t + r) g - l), mul_le_mul_of_nonneg_left hl l0])
    (by simp) (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [add_sub_cancel] at this
  linarith

/-- An unbounded solution on `[0,T)` has a coordinate that tends to infinity at `T`. -/
theorem tendsto_of_unbounded (hM : ∀ g k, 0 ≤ M g k) (hc : 0 ≤ c) {T : ℝ} {u : ℝ → G → ℝ}
    (hu : ∀ S < T, IsSol M c S u) (h0 : ∀ g, 0 ≤ u 0 g)
    (hb : ∀ R, ∃ t, 0 ≤ t ∧ t < T ∧ ∃ g, R < u t g) :
    ∃ g, Tendsto (fun t => u t g) (𝓝[<] T) atTop := by
  by_contra hno
  push Not at hno
  simp only [tendsto_atTop, not_forall] at hno
  choose R hR using hno
  have hS : ∀ g, 0 ≤ ∑ k, M g k := fun g => Finset.sum_nonneg fun k _ => hM g k
  obtain ⟨t, t0, tT, g, hg⟩ := hb (∑ g, |R g| + (c + ∑ g, ∑ k, M g k))
  have a1 : R g ≤ ∑ g, |R g| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun g => |R g|) (fun i _ => abs_nonneg _) (Finset.mem_univ g))
  have a2 : ∑ k, M g k ≤ ∑ g, ∑ k, M g k :=
    Finset.single_le_sum (f := fun g => ∑ k, M g k) (fun i _ => hS i) (Finset.mem_univ g)
  have a3 : 0 ≤ ∑ g, |R g| := Finset.sum_nonneg fun g _ => abs_nonneg _
  have a4 : 0 ≤ ∑ g, ∑ k, M g k := Finset.sum_nonneg fun g _ => hS g
  apply hR g
  filter_upwards [Ioo_mem_nhdsLT tT] with s hs
  have := stays hM hc (hu s hs.2) h0 g t0 (by linarith) s ⟨hs.1.le, le_rfl⟩
  linarith

end BlowupThresholds.Flow
