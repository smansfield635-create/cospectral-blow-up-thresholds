module

public import BlowupThresholds.Star
public import BlowupThresholds.Chain

@[expose] public section

/-! The chain blows up early (Lemma 13). -/

open Set

namespace BlowupThresholds.Blow

open Model

theorem sep_get {ε : ℚ} : ∀ (c : List (ℚ × ℚ)), Cauer.Sep ε c → ∀ i (h : i + 1 < c.length),
    (c.get ⟨i + 1, h⟩).2 < ε * (c.get ⟨i, by omega⟩).2 ∧
    (c.get ⟨i + 1, h⟩).2 / (c.get ⟨i + 1, h⟩).1
      < ε * ((c.get ⟨i, by omega⟩).2 / (c.get ⟨i, by omega⟩).1)
  | [], _, i, h => absurd h (by simp)
  | [_], _, i, h => absurd h (by simp)
  | _ :: _ :: _, hs, 0, _ => hs.1
  | _ :: q :: c, hs, i + 1, h => sep_get (q :: c) hs.2 i (by simpa using h)

variable {R A : ℝ} {c : List (ℚ × ℚ)} {a : Fin c.length → ℕ}

/-- Coupling of level `i + 1` to the level before. -/
noncomputable def cp (R : ℝ) (c : List (ℚ × ℚ)) (i : ℕ) : ℝ :=
  if h : i < c.length then R * (((c.get ⟨i, h⟩).2 : ℝ) / (c.get ⟨i, h⟩).1) else 1

def lev (n : ℕ) : ℕ → Fin (n + 2)
  | 0 => 0
  | i + 1 => if h : i < n then (⟨i, h⟩ : Fin n).succ.succ else 0

noncomputable def dd (R : ℝ) (m : ℕ) (c : List (ℚ × ℚ)) : ℕ → ℝ
  | 0 => m
  | i + 1 => cp R c i

theorem chain_blow (hc : Cauer.Pos c) (hl : 0 < c.length) (hR : 0 < R) (hA : 0 < A)
    (ha : ∀ j, (a j : ℝ) = A * (c.get j).1) {ε : ℚ} (hsep : Cauer.Sep ε c)
    {b T : ℕ → ℝ} {η C D : ℝ} {m : ℕ} (hη : 0 < η) (hε : (ε : ℝ) ≤ η / 3) (hε1 : (ε : ℝ) ≤ 1)
    (hε0 : 0 < (ε : ℝ)) (hC1 : 1 ≤ C) (hCη : 3 ≤ η * C) (hCb : 1 < (b c.length - 1) * C)
    (hb1 : 1 < b c.length)
    (hC : ∀ i < c.length, C ≤ cp R c i) (hT : ∀ i, 0 < T i)
    (hstep : ∀ i < c.length, ∀ d l l' z₀ : ℝ, 0 < d → d ≤ l →
      l ≤ d * (1 + η) → 0 ≤ l' → l' ≤ η * d → b i * d ≤ z₀ →
      z₀ / l * (1 - Real.exp (-l * (T i / d))) < 1 →
      b (i + 1) ≤ Real.exp (-l' * (T i / d))
        * -Real.log (1 - z₀ / l * (1 - Real.exp (-l * (T i / d)))))
    (hbp : ∀ i ≤ c.length, 0 < b i) (hm1 : 1 ≤ m)
    (hma : 1 + ∑ j, ρY R c j * a j ≤ η * m)
    (hmb : 2 + 2 * cp R c 0 ≤ η * m)
    (hW : ∀ g k, 0 ≤ Hub.fill (hubq m a) (hubW (ρY R c) (NY R A c)) D g k) :
    ∃ E > 0, ∀ a₀, b 0 * m ≤ a₀ → ∀ r : Fin (hubq m a 0), ¬ ∃ u : ℝ → Net.V (hubq m a) → ℝ,
      u 0 = Pi.single ⟨0, r⟩ a₀ ∧
      Flow.IsSol (Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW (ρY R c) (NY R A c)) D)) 1 E u := by
  have hapos : ∀ i, 0 < a i := fun i => by
    have : (0 : ℝ) < a i := by rw [ha]; exact mul_pos hA (posS hc i)
    exact_mod_cast this
  have hq := hubq_pos (m := m) (a := a) hm1 hapos
  have NN : ∀ i, NY R A c i i = 0 := fun i => by simp [NY]
  set q := hubq m a with hqdef
  set W₀ := hubW (ρY R c) (NY R A c) with hW₀
  set W := Hub.fill q W₀ D with hWdef
  set lam : ℕ → ℝ := fun i => 1 + Hub.deg q W₀ (lev c.length i) with hlam
  -- total weights
  have cp_eq : ∀ i (h : i < c.length), cp R c i = R * (((c.get ⟨i, h⟩).2 : ℝ) / (c.get ⟨i, h⟩).1) :=
    fun i h => by rw [cp, dif_pos h]
  have dl : ∀ i (h : i < c.length), lam (i + 1)
      = 1 + (cp R c i + R * (Dets.hd (c.drop (i + 1)) / (c.get ⟨i, h⟩).1)) := by
    intro i h
    show 1 + Hub.deg q W₀ (lev c.length (i + 1)) = _
    rw [lev, dif_pos h, hqdef, hW₀, deg2 NN, lev_deg hc hA ha, cp_eq i h]
    ring
  have hdn : ∀ i (h : i < c.length), 0 ≤ R * (Dets.hd (c.drop (i + 1)) / ((c.get ⟨i, h⟩).1 : ℝ)) ∧
      R * (Dets.hd (c.drop (i + 1)) / ((c.get ⟨i, h⟩).1 : ℝ)) ≤ ε * cp R c i := by
    intro i h
    have hS := posS hc ⟨i, h⟩
    have hk := posk hc ⟨i, h⟩
    rw [hd_drop, cp_eq i h]
    split_ifs with h'
    · have hk' := posk hc ⟨i + 1, h'⟩
      refine ⟨by positivity, ?_⟩
      have s := (sep_get c hsep i h').1
      have s' : ((c.get ⟨i + 1, h'⟩).2 : ℝ) ≤ ε * (c.get ⟨i, h⟩).2 := by exact_mod_cast s.le
      calc _ ≤ R * (ε * (c.get ⟨i, h⟩).2 / ((c.get ⟨i, h⟩).1 : ℝ)) := by gcongr
        _ = _ := by ring
    · simp only [zero_div, mul_zero]
      exact ⟨le_rfl, by positivity⟩
  have cpC := hC
  have lam0 : lam 0 = 1 + (m + ∑ j, ρY R c j * a j) := by
    show 1 + Hub.deg q W₀ 0 = _
    rw [hqdef, hW₀, deg0]
  have ρa : 0 ≤ ∑ j, ρY R c j * (a j : ℝ) := Finset.sum_nonneg fun j _ => by
    unfold ρY
    have := posS hc j
    have := posk hc j
    split_ifs <;> positivity
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨E, hE, H⟩ := Cascade.cascade (l := c.length) (b := b) (d := dd R m c) (lam := lam) (T := T)
    (η := η) hT hstep hbp
    (by
      intro i hi
      cases i with
      | zero => exact m1
      | succ i => exact hC1.trans (hC i hi))
    (by
      intro i hi
      cases i with
      | zero => rw [lam0]; show (m : ℝ) ≤ _; linarith
      | succ i =>
        rw [dl i hi]; show cp R c i ≤ _
        have := (hdn i hi).1
        linarith)
    (by
      intro i hi
      cases i with
      | zero => rw [lam0]; show _ ≤ (m : ℝ) * (1 + η); linarith
      | succ i =>
        have hi' : i < c.length := by omega
        rw [dl i hi']; show _ ≤ cp R c i * (1 + η)
        have h1 := (hdn i hi').2
        have h2 := hC i hi'
        have h3 : 0 ≤ cp R c i := by linarith
        have h4 := mul_le_mul_of_nonneg_right hε h3
        have h5 := mul_le_mul_of_nonneg_left h2 hη.le
        nlinarith)
    (by
      intro i hi
      cases i with
      | zero =>
        rw [dl 0 hi]; show _ ≤ η * (m : ℝ)
        have h1 := (hdn 0 hi).2
        have h3 : 0 ≤ cp R c 0 := by linarith [hC 0 hi]
        have h4 := mul_le_mul_of_nonneg_right hε1 h3
        linarith
      | succ i =>
        have hi' : i < c.length := by omega
        rw [dl (i + 1) hi]; show _ ≤ η * cp R c i
        have h1 := (hdn (i + 1) hi).2
        have h2 := hC i hi'
        have h3 : 0 ≤ cp R c i := by linarith
        have h3' : 0 ≤ cp R c (i + 1) := by linarith [hC (i + 1) hi]
        have s := (sep_get c hsep i hi).2
        have s' : cp R c (i + 1) ≤ ε * cp R c i := by
          rw [cp_eq _ hi, cp_eq _ hi']
          have s'' : ((c.get ⟨i + 1, hi⟩).2 : ℝ) / (c.get ⟨i + 1, hi⟩).1
              ≤ ε * (((c.get ⟨i, hi'⟩).2 : ℝ) / (c.get ⟨i, hi'⟩).1) := by exact_mod_cast s.le
          calc _ ≤ R * (ε * (((c.get ⟨i, hi'⟩).2 : ℝ) / (c.get ⟨i, hi'⟩).1)) :=
                mul_le_mul_of_nonneg_left s'' hR.le
            _ = _ := by ring
        have h4 := mul_le_mul_of_nonneg_right hε h3
        have h5 := mul_le_mul_of_nonneg_left h2 hη.le
        have h6 := mul_le_mul_of_nonneg_right hε1 h3'
        nlinarith)
    (by
      have key : ∀ k, k = c.length → lam k < b k * dd R m c k := by
        intro k hk
        cases k with
        | zero => omega
        | succ i =>
          have hi' : i < c.length := by omega
          rw [dl i hi']
          show _ < b (i + 1) * cp R c i
          have e : Dets.hd (c.drop (i + 1)) = 0 := by
            rw [hd_drop, dif_neg (by omega)]
          rw [e, zero_div, mul_zero, add_zero, hk]
          have h2 := hC i hi'
          have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ b c.length - 1)
          linarith
      exact key _ rfl)
  refine ⟨E, hE, ?_⟩
  rintro a₀ ha₀ r ⟨u, u0, hu⟩
  apply H
  have wn : ∀ x y, 0 ≤ Net.wt q W x y := fun x y => by
    unfold Net.wt; split_ifs
    · exact le_rfl
    · exact hW _ _
  have a0 : 0 ≤ a₀ := (mul_nonneg (hbp 0 (Nat.zero_le _)).le (by linarith)).trans ha₀
  have un : ∀ t ∈ Icc 0 E, ∀ x, 0 ≤ u t x := Flow.nonneg wn zero_le_one hu (by
    intro x; rw [u0]
    by_cases h : x = ⟨0, r⟩
    · subst h; simpa using a0
    · simp [Pi.single_eq_of_ne h])
  have Mn : ∀ g k, 0 ≤ Net.M q W g k := fun g k => mul_nonneg (hW g k) (Nat.cast_nonneg _)
  have an : ∀ t ∈ Icc 0 E, ∀ g, 0 ≤ Net.avg q (u t) g := fun t ht g =>
    div_nonneg (Finset.sum_nonneg fun i _ => un t ht _) (Nat.cast_nonneg _)
  -- the differential inequality
  have dineq : ∀ t ∈ Icc 0 E, ∀ g h, h ≠ g →
      Net.avg q (u t) g ^ 2 - (1 + Hub.deg q W₀ g) * Net.avg q (u t) g
        + Net.M q W₀ g h * Net.avg q (u t) h
      ≤ Net.avg q (Flow.rhs (Net.wt q W) 1 (u t)) g := by
    intro t ht g h hgh
    have h1 := Net.rhs_ge Mn (c := 1) (an t ht) g h hgh
    rw [hWdef, Hub.deg_fill, Hub.M_fill hgh.symm] at h1
    exact h1.trans (Net.avg_rhs hq W 1 (u t) g)
  have ex : ∀ g : Fin (c.length + 2), ∃ h, h ≠ g := fun g => by
    by_cases e : g = 0
    · exact ⟨1, by rw [e]; exact (Fin.succ_ne_zero (0 : Fin (c.length + 1)))⟩
    · exact ⟨0, Ne.symm e⟩
  have M0n : ∀ g k, g ≠ k → 0 ≤ Net.M q W₀ g k := fun g k h => by
    rw [← Hub.M_fill (D := D) h]; exact Mn g k
  refine ⟨fun i t => Net.avg q (u t) (lev c.length i),
    fun i t => Net.avg q (Flow.rhs (Net.wt q W) 1 (u t)) (lev c.length i), ?_, ?_, ?_⟩
  · show b 0 * (m : ℝ) ≤ Net.avg q (u 0) 0
    have : Net.avg q (u 0) 0 = a₀ := by
      unfold Net.avg
      rw [u0, Finset.sum_eq_single r]
      · rw [Pi.single_eq_same]
        show a₀ / ((1 : ℕ) : ℝ) = a₀
        simp
      · intro i _ hi
        apply Pi.single_eq_of_ne
        intro h
        apply hi
        simpa using h
      · simp
    rw [this]; exact ha₀
  · intro i _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Net.avg
      exact (continuousOn_finsetSum _ fun j _ => (hu _).1).div_const _
    · exact fun t ht => Net.avg_deriv _ fun x => (hu x).2 t ht
    · exact fun t ht => an t ht _
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      obtain ⟨h, hh⟩ := ex (lev c.length i)
      have h1 := dineq t ht' (lev c.length i) h hh
      have h2 := mul_nonneg (M0n _ _ hh.symm) (an t ht' h)
      show _ - (1 + Hub.deg q W₀ (lev c.length i)) * _ ≤ _
      linarith
  · intro i hi t ht
    have ht' := Ioo_subset_Icc_self ht
    have key : lev c.length i ≠ lev c.length (i + 1) ∧ Net.M q W₀ (lev c.length (i + 1)) (lev c.length i) = cp R c i := by
      cases i with
      | zero =>
        have e1 : lev c.length (0 + 1) = (⟨0, hi⟩ : Fin c.length).succ.succ := by rw [lev, dif_pos hi]
        rw [e1]
        refine ⟨(Fin.succ_ne_zero _).symm, ?_⟩
        show Net.M q W₀ _ 0 = _
        rw [Net.M, hW₀, hqdef, w20, q0, cp_eq 0 hi, ρY]
        simp
      | succ i =>
        have hi' : i < c.length := by omega
        have e1 : lev c.length (i + 1 + 1) = (⟨i + 1, hi⟩ : Fin c.length).succ.succ := by rw [lev, dif_pos hi]
        have e2 : lev c.length (i + 1) = (⟨i, hi'⟩ : Fin c.length).succ.succ := by rw [lev, dif_pos hi']
        rw [e1, e2]
        refine ⟨fun h => ?_, ?_⟩
        · have := Fin.succ_injective _ (Fin.succ_injective _ h)
          simp at this
        · rw [Net.M, hW₀, hqdef, w2, q2, NY_a hc hA ha, cp_eq _ hi]
          rw [if_neg (by simp only []; omega), if_pos rfl]
    have h1 := dineq t ht' (lev c.length (i + 1)) (lev c.length i) key.1
    rw [key.2] at h1
    show cp R c i * _ - (1 + Hub.deg q W₀ (lev c.length (i + 1))) * _ ≤ _
    have := sq_nonneg (Net.avg q (u t) (lev c.length (i + 1)))
    linarith

end BlowupThresholds.Blow
