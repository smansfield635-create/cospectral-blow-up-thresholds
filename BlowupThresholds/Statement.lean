module

public import BlowupThresholds.Defs
public import BlowupThresholds.Main
public import BlowupThresholds.Critical
public import BlowupThresholds.Response

public section

/-! From the internal form of the main theorem (`Main.main`) and the general
facts in `Critical` and `Response` to the public statements. -/

open Matrix Filter Topology

namespace BlowupThresholds

theorem isGraph_of_main {V : Type} {w : V → V → ℝ} (h : Main.IsGraph w) : IsGraph w :=
  ⟨h.symm, h.nonneg, h.loopless, h.connected⟩

/-- No disturbance both dies out and blows up. -/
theorem not_diesOut_of_blowsUp {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} {c : ℝ} {v : V}
    {a : ℝ} (h : BlowsUp w c v a) : ¬ DiesOut w c v a := by
  rintro ⟨u, u0, hu, _⟩
  obtain ⟨T, _, H⟩ := h
  exact H ⟨u, u0, hu T⟩

theorem solution_unique {V : Type} [Fintype V] {w : V → V → ℝ} (hw : IsGraph w) {c : ℝ} (hc : 0 < c)
    {T : ℝ} {u u' : ℝ → V → ℝ} (hu : IsSolution w c T u) (hu' : IsSolution w c T u') (h0 : u 0 = u' 0) :
    ∀ t ∈ Set.Icc 0 T, u t = u' t :=
  Flow.sol_unique hw.nonneg hc.le hu hu' h0

theorem blowsUp_tendsto {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : IsGraph w) (v : V) {a : ℝ} (ha : 0 ≤ a) :
    BlowsUp w c v a ↔ ∃ T > 0, ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ (∀ S < T, IsSolution w c S u) ∧
      ∃ x, Tendsto (fun t => u t x) (𝓝[<] T) atTop := by
  have h0 : ∀ g, 0 ≤ (Pi.single v a : V → ℝ) g := fun g => by
    rcases eq_or_ne g v with rfl | h <;> simp [*]
  refine (Flow.blow_iff hw.nonneg hc.le h0).trans ⟨?_, ?_⟩
  · rintro ⟨T, T0, u, u0, hu, hb⟩
    exact ⟨T, T0, u, u0, hu, Flow.tendsto_of_unbounded hw.nonneg hc.le hu (by rw [u0]; exact h0) hb⟩
  · rintro ⟨T, T0, u, u0, hu, x, hx⟩
    refine ⟨T, T0, u, u0, hu, fun R => ?_⟩
    obtain ⟨t, h1, h2⟩ := ((hx.eventually_gt_atTop R).and (Ioo_mem_nhdsLT T0)).exists
    exact ⟨t, h2.1.le, h2.2, x, h1⟩

/-- There is at most one critical size. -/
theorem criticalSize_unique {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} {c : ℝ} {v : V}
    {θ θ' : ℝ} (h : IsCriticalSize w c v θ) (h' : IsCriticalSize w c v θ') : θ ≤ θ' := by
  by_contra hlt
  push Not at hlt
  exact not_diesOut_of_blowsUp (h'.2.2 ((θ' + θ) / 2) (by linarith))
    (h.2.1 ((θ' + θ) / 2) (by linarith [h.1, h'.1]) (by linarith))

theorem critical_size {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} (hw : IsGraph w)
    {c : ℝ} (hc : 0 < c) (v : V) :
    ∃ θ, IsCriticalSize w c v θ ∧ c ≤ θ ∧ θ ≤ c + ∑ y, w v y ∧ ∀ θ', IsCriticalSize w c v θ' → θ' = θ := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := Flow.critical hw.nonneg hc
    (fun x y => Relation.ReflTransGen.mono (fun a b h => by rwa [hw.symm b a]) _ _ (hw.connected x y)) v
  have h : IsCriticalSize w c v θ := ⟨hc.le.trans h1, h3, h4⟩
  exact ⟨θ, h, h1, h2, fun θ' h' => le_antisymm (criticalSize_unique h' h) (criticalSize_unique h h')⟩

theorem response_eq {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {wX : X → X → ℝ} {wY : Y → Y → ℝ} {v : X} {w : Y}
    (h1 : (laplacian wX).charpoly = (laplacian wY).charpoly)
    (h2 : (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly) (t : ℝ) :
    linearResponse wX v t = linearResponse wY w t :=
  Response.exp_eq _ _ v w h1 h2 (-t)

theorem separated_pair {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (v : X) (w : Y)
    (a b : ℝ), IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (laplacian wX).charpoly = (laplacian wY).charpoly ∧
    (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly ∧
    0 < b ∧ B * b < a ∧
    (∀ a', 0 ≤ a' → a' ≤ a → DiesOut wX c v a') ∧ ∀ b', b ≤ b' → BlowsUp wY c w b' := by
  obtain ⟨X, Y, iX, iY, dX, dY, wX, wY, v, w, a, b, gX, gY, card, s1, s2, hb, hab, hX, hY⟩ :=
    Main.main hc B
  exact ⟨X, Y, iX, iY, dX, dY, wX, wY, v, w, a, b, isGraph_of_main gX, isGraph_of_main gY, card, s1, s2,
    hb, hab, hX, hY⟩

theorem criticalSize_gt {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (v : X) (w : Y),
    IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (laplacian wX).charpoly = (laplacian wY).charpoly ∧
    (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly ∧
    (∀ t, linearResponse wX v t = linearResponse wY w t) ∧
    ∃ θX θY, IsCriticalSize wX c v θX ∧ IsCriticalSize wY c w θY ∧ B * θY < θX := by
  obtain ⟨X, Y, iX, iY, dX, dY, wX, wY, v, w, a, b, gX, gY, card, s1, s2, hb, hab, hX, hY⟩ :=
    separated_pair hc (max B 0)
  obtain ⟨θX, hθX, _⟩ := critical_size gX hc v
  obtain ⟨θY, hθY, _⟩ := critical_size gY hc w
  refine ⟨X, Y, iX, iY, dX, dY, wX, wY, v, w, gX, gY, card, s1, s2, response_eq s1 s2, θX, θY, hθX, hθY, ?_⟩
  have ha : 0 ≤ a := (mul_nonneg (le_max_right B 0) hb.le).trans hab.le
  have h1 : a ≤ θX := by
    by_contra h
    exact not_diesOut_of_blowsUp (hθX.2.2 a (not_le.1 h)) (hX a ha le_rfl)
  have h2 : θY ≤ b := by
    by_contra h
    exact not_diesOut_of_blowsUp (hY b le_rfl) (hθY.2.1 b hb.le (not_le.1 h))
  calc B * θY ≤ max B 0 * θY := mul_le_mul_of_nonneg_right (le_max_left B 0) hθY.1
    _ ≤ max B 0 * b := mul_le_mul_of_nonneg_left h2 (le_max_right B 0)
    _ < a := hab
    _ ≤ θX := h1

end BlowupThresholds
