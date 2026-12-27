module

public import BlowupThresholds

public section

/-!
# Proved solution

The definitions are in `BlowupThresholds.Defs`; the proofs are in the modules of the directory
`BlowupThresholds`.
-/

open Matrix Filter Topology

namespace BlowupThresholds

/-- **Solutions are unique.** Two solutions on `[0, T]` with the same initial values agree on `[0, T]`. So `DiesOut`
and `BlowsUp` are statements about the solution. -/
theorem isSolution_unique {V : Type} [Fintype V] {w : V → V → ℝ} (hw : IsGraph w) {c : ℝ} (hc : 0 < c)
    {T : ℝ} {u u' : ℝ → V → ℝ} (hu : IsSolution w c T u) (hu' : IsSolution w c T u') (h0 : u 0 = u' 0) :
    ∀ t ∈ Set.Icc 0 T, u t = u' t := by
  exact solution_unique hw hc hu hu' h0

/-- **Blow-up means growth to infinity.** For initial size `a ≥ 0`, there is no solution up to some finite time exactly
if there are a finite time `T > 0` and a solution on `[0, T)` with a coordinate that tends to infinity at `T`. -/
theorem blowsUp_iff {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} (hw : IsGraph w) {c : ℝ}
    (hc : 0 < c) (v : V) {a : ℝ} (ha : 0 ≤ a) :
    BlowsUp w c v a ↔ ∃ T > 0, ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ (∀ S < T, IsSolution w c S u) ∧
      ∃ x, Tendsto (fun t => u t x) (𝓝[<] T) atTop := by
  exact blowsUp_tendsto hc hw v ha

/-- **The critical size exists.** For every connected weighted graph, every vertex `v` and every `c > 0` there is
exactly one critical size `θ`, and it lies between `c` and `c` plus the weighted degree of `v`. -/
theorem existsUnique_criticalSize {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ} (hw : IsGraph w)
    {c : ℝ} (hc : 0 < c) (v : V) :
    ∃ θ, IsCriticalSize w c v θ ∧ c ≤ θ ∧ θ ≤ c + ∑ y, w v y ∧ ∀ θ', IsCriticalSize w c v θ' → θ' = θ := by
  exact critical_size hw hc v

/-- **The two spectra determine the linear response.** Equality of spectra is stated as equality of
characteristic polynomials. -/
theorem linearResponse_eq {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {wX : X → X → ℝ} {wY : Y → Y → ℝ} {v : X} {w : Y}
    (h1 : (laplacian wX).charpoly = (laplacian wY).charpoly)
    (h2 : (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly) (t : ℝ) :
    linearResponse wX v t = linearResponse wY w t := by
  exact response_eq h1 h2 t

/-- **Separation of sizes.** For every damping `c > 0` and every `B` there are two connected weighted graphs
of equal order, with the same Laplacian spectrum and the same spectrum after the row and column of the
starting vertex are deleted, and numbers `a` and `b > 0` with `a > B b`, such that on the first graph every
disturbance of size at most `a` dies out, and on the second graph every disturbance of size at least `b`
blows up. Equality of spectra is stated as equality of characteristic polynomials. -/
theorem exists_separated_pair {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (v : X) (w : Y)
    (a b : ℝ), IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (laplacian wX).charpoly = (laplacian wY).charpoly ∧
    (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly ∧
    0 < b ∧ B * b < a ∧
    (∀ a', 0 ≤ a' → a' ≤ a → DiesOut wX c v a') ∧ ∀ b', b ≤ b' → BlowsUp wY c w b' := by
  exact separated_pair hc B

/-- **Main theorem.** For every damping `c > 0` and every `B` there are two finite connected weighted graphs of
equal order, with vertices `v` and `w`, such that
(i) the Laplacians have the same spectrum;
(ii) they have the same spectrum after the row and column of `v`, respectively `w`, are deleted, and `v` and `w`
have the same linear response;
(iii) the critical sizes `θX` at `v` and `θY` at `w` exist and satisfy `θX > B θY`. -/
theorem exists_criticalSize_gt {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (v : X) (w : Y),
    IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (laplacian wX).charpoly = (laplacian wY).charpoly ∧
    (deletedLaplacian wX v).charpoly = (deletedLaplacian wY w).charpoly ∧
    (∀ t, linearResponse wX v t = linearResponse wY w t) ∧
    ∃ θX θY, IsCriticalSize wX c v θX ∧ IsCriticalSize wY c w θY ∧ B * θY < θX := by
  exact criticalSize_gt hc B

end BlowupThresholds
