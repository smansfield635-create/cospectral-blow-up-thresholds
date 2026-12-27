module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Star and chain with the same response, over the rational numbers (Lemmas 11 and 13).
A star is a list of pairs `(N, μ)`, a chain a list of pairs `(S, k)`, first level first. -/

open Polynomial Filter Topology

namespace BlowupThresholds.Cauer

/-- Numerator of the chain response. -/
noncomputable def chainPQ : List (ℚ × ℚ) → ℚ[X] × ℚ[X]
  | [] => (0, 1)
  | (S, k) :: c =>
    (C k * (C S * X * (chainPQ c).2 + (chainPQ c).1),
      (C k + C S * X) * (chainPQ c).2 + (chainPQ c).1)

noncomputable def starPQ : List (ℚ × ℚ) → ℚ[X] × ℚ[X]
  | [] => (0, 1)
  | (N, μ) :: c =>
    ((starPQ c).1 * (X + C μ) + C (N * μ) * X * (starPQ c).2, (X + C μ) * (starPQ c).2)

def Pos (c : List (ℚ × ℚ)) : Prop := ∀ p ∈ c, 0 < p.1 ∧ 0 < p.2

/-- Same response up to a common factor. -/
def Match (s c : List (ℚ × ℚ)) : Prop :=
  ∃ r : ℚ, 0 < r ∧ (chainPQ c).1 = C r * (starPQ s).1 ∧ (chainPQ c).2 = C r * (starPQ s).2

theorem chain_facts (c : List (ℚ × ℚ)) (h : Pos c) :
    (chainPQ c).1.natDegree ≤ c.length ∧ (chainPQ c).2.natDegree ≤ c.length ∧
    0 < (chainPQ c).2.coeff c.length ∧
    (chainPQ c).1.coeff 0 = 0 ∧ 0 < (chainPQ c).2.coeff 0 ∧
    (chainPQ c).1.coeff 1 = (c.map Prod.fst).sum * (chainPQ c).2.coeff 0 := by
  induction c with
  | nil => simp [chainPQ]
  | cons p c ih =>
    obtain ⟨S, k⟩ := p
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨hS, hk⟩ := h (S, k) List.mem_cons_self
    simp only at hS hk
    have a1 : (C S * X * (chainPQ c).2).natDegree ≤ c.length + 1 := by
      calc _ ≤ (C S * X).natDegree + (chainPQ c).2.natDegree := natDegree_mul_le
        _ ≤ 1 + c.length := add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) h2
        _ = _ := by ring
    have a2 : (C k * (chainPQ c).2).natDegree ≤ c.length + 1 :=
      (natDegree_C_mul_le _ _).trans (h2.trans (Nat.le_succ _))
    have a3 : (chainPQ c).1.natDegree ≤ c.length + 1 := h1.trans (Nat.le_succ _)
    have e2 : (chainPQ ((S, k) :: c)).2
        = C k * (chainPQ c).2 + C S * ((chainPQ c).2 * X) + (chainPQ c).1 := by
      simp only [chainPQ]; ring
    have e1 : (chainPQ ((S, k) :: c)).1
        = C k * (C S * ((chainPQ c).2 * X) + (chainPQ c).1) := by
      simp only [chainPQ]; ring
    have z1 : (chainPQ c).1.coeff (c.length + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have z2 : (chainPQ c).2.coeff (c.length + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [chainPQ, List.length_cons]
      exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le a1 a3)
    · simp only [chainPQ, List.length_cons, add_mul]
      exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le a2 a1) a3
    · rw [e2]
      simp only [List.length_cons, coeff_add, coeff_C_mul, coeff_mul_X, z1, z2]
      simpa using mul_pos hS h3
    · rw [e1]; simp [coeff_C_mul, h4]
    · rw [e2]; simp only [coeff_add, coeff_C_mul, mul_coeff_zero, coeff_X_zero, h4]
      simpa using mul_pos hk h5
    · rw [e1, e2]
      have : (1 : ℕ) = 0 + 1 := rfl
      rw [this]
      simp only [coeff_add, coeff_C_mul, coeff_mul_X, mul_coeff_zero, coeff_X_zero]
      rw [show (0 + 1 : ℕ) = 1 from rfl, h6, h4]
      simp only [List.map_cons, List.sum_cons, coeff_C_zero]
      ring

/-- Coefficientwise convergence. -/
def Tp (P : ℕ → ℚ[X]) (p : ℚ[X]) : Prop :=
  ∀ j, Tendsto (fun n => (P n).coeff j) atTop (𝓝 (p.coeff j))

theorem Tp.sub {P Q : ℕ → ℚ[X]} {p q : ℚ[X]} (h : Tp P p) (g : Tp Q q) :
    Tp (fun n => P n - Q n) (p - q) := fun j => by
  simpa using (h j).sub (g j)

theorem Tp.smul {P : ℕ → ℚ[X]} {p : ℚ[X]} {a : ℕ → ℚ} {b : ℚ} (h : Tp P p)
    (g : Tendsto a atTop (𝓝 b)) : Tp (fun n => C (a n) * P n) (C b * p) := fun j => by
  simpa using g.mul (h j)

theorem Tp.X_mul {P : ℕ → ℚ[X]} {p : ℚ[X]} (h : Tp P p) :
    Tp (fun n => X * P n) (X * p) := fun j => by
  cases j with
  | zero => simp
  | succ j => simpa [coeff_X_mul] using h j

theorem deg_drop {p : ℚ[X]} {m : ℕ} (h : p.natDegree ≤ m + 1) (h0 : p.coeff (m + 1) = 0) :
    p.natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  intro j hj
  rcases Nat.lt_or_ge (m + 1) j with h1 | h1
  · exact h j h1
  · obtain rfl : j = m + 1 := by omega
    exact h0

/-- Continuity of the passage to the chain, at a point where the last level degenerates. -/
theorem peel (c : List (ℚ × ℚ)) : Pos c → ∀ P Q : ℕ → ℚ[X],
    (∀ᶠ n in atTop, (P n).natDegree ≤ c.length + 1 ∧ (Q n).natDegree ≤ c.length + 1 ∧
      (P n).coeff 0 = 0 ∧ 0 < (Q n).coeff 0) →
    Tp P (X * (chainPQ c).1) → Tp Q (X * (chainPQ c).2) →
    Tendsto (fun n => (P n).coeff 1 / (Q n).coeff 0) atTop (𝓝 ((c.map Prod.fst).sum + 1)) →
    ∃ (L : List (ℕ → ℚ × ℚ)) (S k : ℕ → ℚ),
      List.Forall₂ (fun f p => Tendsto f atTop (𝓝 p)) L c ∧
      Tendsto S atTop (𝓝 1) ∧ Tendsto k atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < k n ∧ ∃ r : ℚ, 0 < r ∧
        P n = C r * (chainPQ (L.map (· n) ++ [(S n, k n)])).1 ∧
        Q n = C r * (chainPQ (L.map (· n) ++ [(S n, k n)])).2 := by
  induction c with
  | nil =>
    intro _ P Q hev hP hQ hR
    refine ⟨[], fun n => (P n).coeff 1 / (Q n).coeff 0, fun n => (P n).coeff 1 / (Q n).coeff 1,
      List.Forall₂.nil, by simpa using hR, ?_, ?_⟩
    · have := (hP 1).div (hQ 1) (by simp [chainPQ])
      simp only [chainPQ, mul_zero, mul_one, coeff_zero, coeff_X_one, zero_div] at this
      exact this
    · have hb : ∀ᶠ n in atTop, 0 < (Q n).coeff 1 := by
        have := hQ 1
        simp only [chainPQ, mul_one, coeff_X_one] at this
        exact this.eventually_const_lt one_pos
      have hs : ∀ᶠ n in atTop, 0 < (P n).coeff 1 / (Q n).coeff 0 := by
        have h1 : (0 : ℚ) < ((([] : List (ℚ × ℚ)).map Prod.fst).sum + 1) := by simp
        exact hR.eventually_const_lt h1
      filter_upwards [hev, hb, hs] with n ⟨d1, d2, p0, q0⟩ hb hs
      have ha : 0 < (P n).coeff 1 := by
        have := mul_pos hs q0
        rwa [div_mul_cancel₀ _ q0.ne'] at this
      refine ⟨div_pos ha hb, (Q n).coeff 0 * (Q n).coeff 1 / (P n).coeff 1, by positivity, ?_, ?_⟩
      · have e : P n = C ((P n).coeff 1) * X := by
          conv_lhs => rw [eq_X_add_C_of_natDegree_le_one d1]
          simp [p0]
        simp only [List.map_nil, List.nil_append, chainPQ, mul_one, add_zero]
        rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
        conv_lhs => rw [e]
        congr 2
        field_simp
      · simp only [List.map_nil, List.nil_append, chainPQ, mul_one, add_zero]
        rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
        conv_lhs => rw [eq_X_add_C_of_natDegree_le_one d2]
        rw [add_comm]
        congr 2
        · congr 1; field_simp
        · congr 1; field_simp
  | cons p c ih =>
    obtain ⟨S, k⟩ := p
    intro hpos P Q hev hP hQ hR
    have hc : Pos c := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    obtain ⟨hS, hk⟩ := hpos (S, k) List.mem_cons_self
    simp only at hS hk
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := chain_facts c hc
    set m := c.length with hm
    set q := (chainPQ c).2.coeff m with hq
    have z1 : (chainPQ c).1.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have z2 : (chainPQ c).2.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have tP : Tendsto (fun n => (P n).coeff (m + 2)) atTop (𝓝 (k * (S * q))) := by
      have := hP (m + 2)
      have e : (X * (chainPQ ((S, k) :: c)).1).coeff (m + 2) = k * (S * q) := by
        have : (chainPQ ((S, k) :: c)).1
            = C k * (C S * (X * (chainPQ c).2) + (chainPQ c).1) := by simp only [chainPQ]; ring
        rw [this, show m + 2 = (m + 1) + 1 from rfl, coeff_X_mul]
        simp [coeff_X_mul, z1, hq]
      rwa [e] at this
    have tQ : Tendsto (fun n => (Q n).coeff (m + 2)) atTop (𝓝 (S * q)) := by
      have := hQ (m + 2)
      have e : (X * (chainPQ ((S, k) :: c)).2).coeff (m + 2) = S * q := by
        have : (chainPQ ((S, k) :: c)).2
            = C k * (chainPQ c).2 + C S * (X * (chainPQ c).2) + (chainPQ c).1 := by
          simp only [chainPQ]; ring
        rw [this, show m + 2 = (m + 1) + 1 from rfl, coeff_X_mul]
        simp [coeff_X_mul, z1, z2, hq]
      rwa [e] at this
    have hSq : 0 < S * q := mul_pos hS f3
    let kn : ℕ → ℚ := fun n => (P n).coeff (m + 2) / (Q n).coeff (m + 2)
    have tk : Tendsto kn atTop (𝓝 k) := by
      have := tP.div tQ hSq.ne'
      rwa [mul_div_assoc, div_self hSq.ne', mul_one] at this
    let Q' : ℕ → ℚ[X] := fun n => C (1 / kn n ^ 2) * (C (kn n) * Q n - P n)
    have tQ' : Tp Q' (X * (chainPQ c).2) := by
      have h1 : Tendsto (fun n => 1 / kn n ^ 2) atTop (𝓝 (1 / k ^ 2)) :=
        tendsto_const_nhds.div (tk.pow 2) (by positivity)
      have := ((hQ.smul tk).sub hP).smul h1
      have e : C (1 / k ^ 2) * (C k * (X * (chainPQ ((S, k) :: c)).2)
          - X * (chainPQ ((S, k) :: c)).1) = X * (chainPQ c).2 := by
        simp only [chainPQ]
        have : C (1 / k ^ 2) * (C k * C k) = (1 : ℚ[X]) := by
          rw [← C_mul, ← C_mul]; rw [show 1 / k ^ 2 * (k * k) = 1 by field_simp]; simp
        linear_combination (X * (chainPQ c).2) * this
      rwa [e] at this
    have tq : Tendsto (fun n => (Q' n).coeff (m + 1)) atTop (𝓝 q) := by
      simpa [coeff_X_mul] using tQ' (m + 1)
    let Sn : ℕ → ℚ := fun n => (P n).coeff (m + 2) / (kn n * (Q' n).coeff (m + 1))
    have tS : Tendsto Sn atTop (𝓝 S) := by
      have := tP.div (tk.mul tq) (mul_pos hk f3).ne'
      have e : k * (S * q) / (k * q) = S := by
        have := f3.ne'; field_simp
      rwa [e] at this
    let P' : ℕ → ℚ[X] := fun n => C (1 / kn n) * P n - C (Sn n) * (X * Q' n)
    have tP' : Tp P' (X * (chainPQ c).1) := by
      have h1 : Tendsto (fun n => 1 / kn n) atTop (𝓝 (1 / k)) :=
        tendsto_const_nhds.div tk hk.ne'
      have := (hP.smul h1).sub (tQ'.X_mul.smul tS)
      have e : C (1 / k) * (X * (chainPQ ((S, k) :: c)).1) - C S * (X * (X * (chainPQ c).2))
          = X * (chainPQ c).1 := by
        simp only [chainPQ]
        have : C (1 / k) * C k = (1 : ℚ[X]) := by
          rw [← C_mul]; rw [show 1 / k * k = 1 by field_simp]; simp
        linear_combination (X * (C S * X * (chainPQ c).2 + (chainPQ c).1)) * this
      rwa [e] at this
    have ek : ∀ᶠ n in atTop, 0 < kn n := tk.eventually_const_lt hk
    have eS : ∀ᶠ n in atTop, 0 < Sn n := tS.eventually_const_lt hS
    have eq' : ∀ᶠ n in atTop, 0 < (Q' n).coeff (m + 1) := tq.eventually_const_lt f3
    have eQ : ∀ᶠ n in atTop, 0 < (Q n).coeff (m + 2) := tQ.eventually_const_lt hSq
    have q0 : ∀ n, (P n).coeff 0 = 0 → 0 < kn n → (Q' n).coeff 0 = (Q n).coeff 0 / kn n := by
      intro n h0 hk
      simp only [Q', coeff_C_mul, coeff_sub, h0]
      field_simp; ring
    have p1 : ∀ n, (P' n).coeff 1 = (P n).coeff 1 / kn n - Sn n * (Q' n).coeff 0 := by
      intro n
      have e : (X * Q' n).coeff 1 = (Q' n).coeff 0 := coeff_X_mul _ 0
      simp only [P', coeff_C_mul, coeff_sub, e]
      ring
    obtain ⟨L, S', k', g1, g2, g3, g4⟩ := ih hc P' Q' (by
      filter_upwards [hev, ek, eq', eQ] with n ⟨d1, d2, p0, q00⟩ hk hq' hQ2
      have hd : (Q' n).natDegree ≤ m + 1 := by
        refine (natDegree_C_mul_le _ _).trans (deg_drop ?_ ?_)
        · exact (natDegree_sub_le_of_le (natDegree_C_mul_le _ _) le_rfl).trans (max_le d2 d1)
        · simp only [coeff_sub, coeff_C_mul]
          show kn n * (Q n).coeff (m + 2) - (P n).coeff (m + 2) = 0
          simp only [kn]
          rw [div_mul_cancel₀ _ hQ2.ne', sub_self]
      refine ⟨?_, hd, ?_, ?_⟩
      · refine deg_drop ((natDegree_sub_le_of_le (natDegree_C_mul_le _ _)
          (natDegree_C_mul_le _ _)).trans (max_le d1 ?_)) ?_
        · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
        · simp only [P', coeff_sub, coeff_C_mul, coeff_X_mul]
          show 1 / kn n * (P n).coeff (m + 2) - Sn n * (Q' n).coeff (m + 1) = 0
          simp only [Sn]
          have := hq'.ne'
          field_simp
          ring
      · simp [P', p0]
      · rw [q0 n p0 hk]; exact div_pos q00 hk) tP' tQ' (by
      have := hR.sub tS
      have e : (((S, k) :: c).map Prod.fst).sum + 1 - S = (c.map Prod.fst).sum + 1 := by
        simp only [List.map_cons, List.sum_cons]; ring
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [hev, ek] with n ⟨d1, d2, p0, q00⟩ hk
      rw [p1 n, q0 n p0 hk]
      field_simp)
    refine ⟨(fun n => (Sn n, kn n)) :: L, S', k', List.Forall₂.cons (tS.prodMk_nhds tk) g1,
      g2, g3, ?_⟩
    filter_upwards [g4, ek] with n ⟨h1, r, hr, h2, h3⟩ hk
    refine ⟨h1, r, hr, ?_, ?_⟩
    · have e : P n = C (kn n) * (C (Sn n) * X * Q' n + P' n) := by
        simp only [P']
        have : C (kn n) * C (1 / kn n) = (1 : ℚ[X]) := by
          rw [← C_mul]; rw [show kn n * (1 / kn n) = 1 by field_simp]; simp
        linear_combination (-P n) * this
      simp only [List.map_cons, List.cons_append, chainPQ]
      rw [e, h2, h3]; ring
    · have e : Q n = (C (kn n) + C (Sn n) * X) * Q' n + P' n := by
        simp only [P', Q']
        have t1 : C (kn n) * (C (1 / kn n ^ 2) * C (kn n)) = (1 : ℚ[X]) := by
          rw [← C_mul, ← C_mul]; rw [show kn n * (1 / kn n ^ 2 * kn n) = 1 by field_simp]; simp
        have t2 : C (kn n) * C (1 / kn n ^ 2) = (C (1 / kn n) : ℚ[X]) := by
          rw [← C_mul]; congr 1; field_simp
        linear_combination (-Q n) * t1 + (P n) * t2
      simp only [List.map_cons, List.cons_append, chainPQ]
      rw [e, h2, h3]; ring

/-- Each level is much slower than the one before. -/
def Sep (ε : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: c => (q.2 < ε * p.2 ∧ q.2 / q.1 < ε * (p.2 / p.1)) ∧ Sep ε (q :: c)

theorem sep_lim {ε : ℚ} (hε : 0 < ε) (c : List (ℚ × ℚ)) : ∀ (L : List (ℕ → ℚ × ℚ))
    (S k : ℕ → ℚ), Pos c → Sep ε c → List.Forall₂ (fun f p => Tendsto f atTop (𝓝 p)) L c →
    Tendsto S atTop (𝓝 1) → Tendsto k atTop (𝓝 0) →
    ∀ᶠ n in atTop, Sep ε (L.map (· n) ++ [(S n, k n)]) := by
  have two : ∀ (f g : ℕ → ℚ × ℚ) (p q : ℚ × ℚ), Tendsto f atTop (𝓝 p) → Tendsto g atTop (𝓝 q) →
      p.1 ≠ 0 → q.1 ≠ 0 → q.2 < ε * p.2 → q.2 / q.1 < ε * (p.2 / p.1) →
      ∀ᶠ n in atTop, (g n).2 < ε * (f n).2 ∧ (g n).2 / (g n).1 < ε * ((f n).2 / (f n).1) := by
    intro f g p q hf hg hp hq h1 h2
    have f1 := (continuous_fst.tendsto p).comp hf
    have f2 := (continuous_snd.tendsto p).comp hf
    have g1 := (continuous_fst.tendsto q).comp hg
    have g2 := (continuous_snd.tendsto q).comp hg
    exact (g2.eventually_lt (f2.const_mul ε) h1).and
      ((g2.div g1 hq).eventually_lt ((f2.div f1 hp).const_mul ε) h2)
  induction c with
  | nil =>
    intro L S k _ _ hL _ _
    cases hL
    exact Eventually.of_forall fun n => by simp [Sep]
  | cons p c ih =>
    intro L S k hp hs hL hS hk
    cases hL with
    | @cons f _ L _ hf hL =>
      obtain ⟨p1, p2⟩ := hp p List.mem_cons_self
      have hp' : Pos c := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      cases hL with
      | nil =>
        filter_upwards [two f (fun n => (S n, k n)) p (1, 0) hf (hS.prodMk_nhds hk) p1.ne'
          one_ne_zero (mul_pos hε p2) (by
            simp only [zero_div]; exact mul_pos hε (div_pos p2 p1))] with n hn
        exact ⟨hn, trivial⟩
      | @cons g q L c hg hL =>
        obtain ⟨q1, q2⟩ := hp' q List.mem_cons_self
        filter_upwards [two f g p q hf hg p1.ne' q1.ne' hs.1.1 hs.1.2,
          ih (g :: L) S k hp' hs.2 (List.Forall₂.cons hg hL) hS hk] with n h1 h2
        exact ⟨h1, h2⟩

theorem pos_lim (c : List (ℚ × ℚ)) : ∀ (L : List (ℕ → ℚ × ℚ)), Pos c →
    List.Forall₂ (fun f p => Tendsto f atTop (𝓝 p)) L c →
    ∀ᶠ n in atTop, Pos (L.map (· n)) := by
  induction c with
  | nil => intro L _ hL; cases hL; exact Eventually.of_forall fun n => by simp [Pos]
  | cons p c ih =>
    intro L hp hL
    cases hL with
    | @cons f _ L _ hf hL =>
      obtain ⟨p1, p2⟩ := hp p List.mem_cons_self
      filter_upwards [ih L (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hL,
        ((continuous_fst.tendsto p).comp hf).eventually_const_lt p1,
        ((continuous_snd.tendsto p).comp hf).eventually_const_lt p2] with n h1 h2 h3
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨h2, h3⟩
      · exact h1 q hq

/-- Rational star and chain with the same response and as well separated as we like. -/
theorem exists_pair {ε : ℚ} (hε : 0 < ε) (l : ℕ) :
    ∃ s c : List (ℚ × ℚ), s.length = l ∧ c.length = l ∧ Pos s ∧ Pos c ∧ Match s c ∧ Sep ε c ∧
      (∀ p ∈ s, p.1 = 1) := by
  induction l with
  | zero => exact ⟨[], [], rfl, rfl, by simp [Pos], by simp [Pos],
      ⟨1, one_pos, by simp [chainPQ, starPQ], by simp [chainPQ, starPQ]⟩, trivial, by simp⟩
  | succ l ih =>
    obtain ⟨s, c, ls, lc, ps, pc, ⟨r, hr, r1, r2⟩, hsep, h1⟩ := ih
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := chain_facts c pc
    let μ : ℕ → ℚ := fun n => 1 / ((n : ℚ) + 1)
    have mp : ∀ n, 0 < μ n := fun n => by positivity
    have mt : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let P : ℕ → ℚ[X] := fun n => X * (chainPQ c).1
      + (C (μ n) * (chainPQ c).1 + C (μ n) * (X * (chainPQ c).2))
    let Q : ℕ → ℚ[X] := fun n => X * (chainPQ c).2 + C (μ n) * (chainPQ c).2
    have tc : ∀ p : ℚ[X], Tp (fun n => C (μ n) * p) 0 := fun p j => by
      simpa using mt.mul_const (p.coeff j)
    have tP : Tp P (X * (chainPQ c).1) := fun j => by
      have := (tendsto_const_nhds (x := (X * (chainPQ c).1).coeff j) (f := atTop)).add
        ((tc (chainPQ c).1 j).add (tc (X * (chainPQ c).2) j))
      simpa [P] using this
    have tQ : Tp Q (X * (chainPQ c).2) := fun j => by
      have := (tendsto_const_nhds (x := (X * (chainPQ c).2).coeff j) (f := atTop)).add
        (tc (chainPQ c).2 j)
      simpa [Q] using this
    have dX : ∀ p : ℚ[X], p.natDegree ≤ c.length → (X * p).natDegree ≤ c.length + 1 :=
      fun p hp => natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have dC : ∀ (a : ℚ) (p : ℚ[X]), p.natDegree ≤ c.length + 1 →
        (C a * p).natDegree ≤ c.length + 1 := fun a p hp => (natDegree_C_mul_le _ _).trans hp
    have q0 : ∀ n, (Q n).coeff 0 = μ n * (chainPQ c).2.coeff 0 := fun n => by simp [Q]
    obtain ⟨L, S, k, g1, g2, g3, g4⟩ := peel c pc P Q (Eventually.of_forall fun n =>
      ⟨natDegree_add_le_of_degree_le (dX _ f1) (natDegree_add_le_of_degree_le
          (dC _ _ (f1.trans (Nat.le_succ _))) (dC _ _ (dX _ f2))),
        natDegree_add_le_of_degree_le (dX _ f2) (dC _ _ (f2.trans (Nat.le_succ _))),
        by simp [P, f4], by rw [q0]; exact mul_pos (mp n) f5⟩) tP tQ (by
      refine tendsto_const_nhds.congr fun n => ?_
      have e : (P n).coeff 1 = μ n * (chainPQ c).1.coeff 1 + μ n * (chainPQ c).2.coeff 0 := by
        have e1 : ∀ p : ℚ[X], (X * p).coeff 1 = p.coeff 0 := fun p => coeff_X_mul p 0
        simp only [P, coeff_add, coeff_C_mul, e1, f4, zero_add]
      rw [e, q0, f6, eq_div_iff (mul_pos (mp n) f5).ne']
      ring)
    have hS : ∀ᶠ n in atTop, 0 < S n := g2.eventually_const_lt one_pos
    obtain ⟨n, ⟨hk, r', hr', e1, e2⟩, h2, h3, h4⟩ :=
      (g4.and ((sep_lim hε c L S k pc hsep g1 g2 g3).and ((pos_lim c L pc g1).and hS))).exists
    refine ⟨(1, μ n) :: s, L.map (· n) ++ [(S n, k n)], by simp [ls], by
      simp [g1.length_eq, lc], ?_, ?_, ⟨r / r', div_pos hr hr', ?_, ?_⟩, h2, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨one_pos, mp n⟩
      · exact ps p hp
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h3 p hp
      · rw [List.mem_singleton] at hp; subst hp; exact ⟨h4, hk⟩
    · have e : P n = C r * (starPQ ((1, μ n) :: s)).1 := by
        simp only [P, starPQ, r1, r2, one_mul]; ring
      have t : C (1 / r') * C r' = (1 : ℚ[X]) := by
        rw [← C_mul]; rw [show 1 / r' * r' = 1 by field_simp]; simp
      have t2 : C (r / r') = C (1 / r') * (C r : ℚ[X]) := by rw [← C_mul]; congr 1; ring
      rw [t2, mul_assoc, ← e, e1, ← mul_assoc, t, one_mul]
    · have e : Q n = C r * (starPQ ((1, μ n) :: s)).2 := by
        simp only [Q, starPQ, r2]; ring
      have t : C (1 / r') * C r' = (1 : ℚ[X]) := by
        rw [← C_mul]; rw [show 1 / r' * r' = 1 by field_simp]; simp
      have t2 : C (r / r') = C (1 / r') * (C r : ℚ[X]) := by rw [← C_mul]; congr 1; ring
      rw [t2, mul_assoc, ← e, e2, ← mul_assoc, t, one_mul]
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact h1 p hp

end BlowupThresholds.Cauer
