module

public import BlowupThresholds.Flow
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Weighted graphs whose vertices come in groups; the weight depends only on the groups. -/

open Set Filter Topology Matrix

namespace BlowupThresholds.Net

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Vertices: `q g` copies of the group `g`. -/
abbrev V (q : G → ℕ) := Σ g : G, Fin (q g)

/-- Weights of the graph. There are no loops. -/
def wt (q : G → ℕ) (W : G → G → ℝ) (x y : V q) : ℝ := if x = y then 0 else W x.1 y.1

/-- Weights between groups. -/
def M (q : G → ℕ) (W : G → G → ℝ) (g k : G) : ℝ := W g k * q k

theorem sum_wt (q : G → ℕ) (W : G → G → ℝ) (x : V q) (f : V q → ℝ) :
    ∑ y, wt q W x y * (f y - f x) = ∑ k, W x.1 k * ∑ i : Fin (q k), (f ⟨k, i⟩ - f x) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold wt
  split_ifs with h
  · rw [← h]; simp
  · rfl

theorem rhs_lift (q : G → ℕ) (W : G → G → ℝ) (c : ℝ) (z : G → ℝ) (x : V q) :
    Flow.rhs (wt q W) c (fun y => z y.1) x = Flow.rhs (M q W) c z x.1 := by
  unfold Flow.rhs
  rw [sum_wt q W x (fun y => z y.1)]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A solution on the groups gives a solution on the graph. -/
theorem lift {q : G → ℕ} {W : G → G → ℝ} {c T : ℝ} {z : ℝ → G → ℝ}
    (hz : Flow.IsSol (M q W) c T z) : Flow.IsSol (wt q W) c T (fun t x => z t x.1) := fun x =>
  ⟨(hz x.1).1, fun t ht => by rw [rhs_lift]; exact (hz x.1).2 t ht⟩

/-- Average over a group. -/
noncomputable def avg (q : G → ℕ) (u : V q → ℝ) (g : G) : ℝ := (∑ i, u ⟨g, i⟩) / q g

theorem avg_rhs {q : G → ℕ} (hq : ∀ g, 0 < q g) (W : G → G → ℝ) (c : ℝ) (u : V q → ℝ) (g : G) :
    Flow.rhs (M q W) c (avg q u) g ≤ avg q (Flow.rhs (wt q W) c u) g := by
  have hq' : ∀ g, (0 : ℝ) < q g := fun g => by exact_mod_cast hq g
  have sa : ∀ k, ∑ i, u ⟨k, i⟩ = q k * avg q u k := fun k => by
    rw [avg, mul_div_cancel₀ _ (hq' k).ne']
  have e1 : ∑ i : Fin (q g), ∑ y, wt q W ⟨g, i⟩ y * (u y - u ⟨g, i⟩)
      = q g * ∑ k, M q W g k * (avg q u k - avg q u g) := by
    simp_rw [sum_wt]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum]
    have : ∑ i : Fin (q g), ∑ j : Fin (q k), (u ⟨k, j⟩ - u ⟨g, i⟩)
        = q g * (q k * avg q u k) - q k * (q g * avg q u g) := by
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_const, ← sa k, ← sa g]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mul_sum]
    rw [this, M]; ring
  have e2 : (q g : ℝ) * avg q u g ^ 2 ≤ ∑ i, u ⟨g, i⟩ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (q g))))
      (f := fun i => u ⟨g, i⟩)
    rw [sa g, Finset.card_univ, Fintype.card_fin] at this
    have h := hq' g
    have : (q g : ℝ) * (q g * avg q u g ^ 2) ≤ q g * ∑ i, u ⟨g, i⟩ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this h
  have e3 : ∑ i, Flow.rhs (wt q W) c u ⟨g, i⟩
      = q g * ∑ k, M q W g k * (avg q u k - avg q u g) - c * (q g * avg q u g)
        + ∑ i, u ⟨g, i⟩ ^ 2 := by
    simp only [Flow.rhs]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, ← Finset.mul_sum, sa g]
  rw [avg, e3, le_div_iff₀ (hq' g), Flow.rhs]
  nlinarith

theorem avg_deriv {q : G → ℕ} {u : ℝ → V q → ℝ} {u' : V q → ℝ} {t : ℝ} (g : G)
    (h : ∀ x, HasDerivAt (fun t => u t x) (u' x) t) :
    HasDerivAt (fun t => avg q (u t) g) (avg q u' g) t := by
  unfold avg
  exact (HasDerivAt.fun_sum fun i _ => h ⟨g, i⟩).div_const _

/-- What a group receives from one other group. -/
theorem rhs_ge {N : G → G → ℝ} (hN : ∀ g k, 0 ≤ N g k) {c : ℝ} {z : G → ℝ} (hz : ∀ g, 0 ≤ z g)
    (g h : G) (hgh : h ≠ g) :
    z g ^ 2 - (c + ∑ k ∈ Finset.univ.erase g, N g k) * z g + N g h * z h ≤ Flow.rhs N c z g := by
  unfold Flow.rhs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
  have : N g h * z h ≤ ∑ k ∈ Finset.univ.erase g, N g k * z k :=
    Finset.single_le_sum (f := fun k => N g k * z k) (fun k _ => mul_nonneg (hN g k) (hz k))
      (Finset.mem_erase.2 ⟨hgh, Finset.mem_univ h⟩)
  have e : ∑ k ∈ Finset.univ.erase g, N g k * (z k - z g)
      = ∑ k ∈ Finset.univ.erase g, N g k * z k - (∑ k ∈ Finset.univ.erase g, N g k) * z g := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]; linarith

/-- Laplacian of a weighted graph. -/
def lap {U : Type*} [Fintype U] [DecidableEq U] (w : U → U → ℝ) : Matrix U U ℝ :=
  Matrix.diagonal (fun x => ∑ y, w x y) - Matrix.of w

/-- The matrix with entry `W` between groups, on a part of the vertices. -/
def E (q : G → ℕ) (W : G → G → ℝ) : Matrix (V q) (V q) ℝ := Matrix.of fun x y => W x.1 y.1

theorem lap_eq {q : G → ℕ} {W : G → G → ℝ} {D : ℝ} (h : ∀ g, ∑ k, M q W g k = D) :
    lap (wt q W) = Matrix.scalar (V q) D - E q W := by
  ext x y
  have s : ∑ y, wt q W x y = D - W x.1 x.1 := by
    have h1 : ∑ y : V q, W x.1 y.1 = D := by
      rw [← h x.1, Fintype.sum_sigma]
      simp [M, mul_comm]
    have h2 : ∑ y : V q, wt q W x y = ∑ y : V q, W x.1 y.1 - W x.1 x.1 := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        ← Finset.sum_erase_add Finset.univ (fun y : V q => W x.1 y.1) (Finset.mem_univ x)]
      have : wt q W x x = 0 := by simp [wt]
      rw [this, add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      rw [wt, if_neg (Ne.symm (Finset.ne_of_mem_erase hy))]
    rw [h2, h1]
  simp only [lap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, E, Matrix.scalar_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_pos rfl, s]; simp [wt]
  · simp [hxy, wt]

/-- Characteristic polynomial of `E` restricted to `U`, through the groups. -/
theorem charpoly_E {U : Type*} [Fintype U] [DecidableEq U] (p : U → G) (W : G → G → ℝ) :
    Polynomial.X ^ Fintype.card G * (Matrix.of fun x y : U => W (p x) (p y)).charpoly
      = Polynomial.X ^ Fintype.card U *
        (Matrix.of fun g k : G => (Fintype.card {x // p x = g} : ℝ) * W g k).charpoly := by
  have h := Matrix.charpoly_mul_comm' (Matrix.of fun (x : U) (g : G) => W (p x) g)
    (Matrix.of fun (g : G) (y : U) => if p y = g then (1 : ℝ) else 0)
  have e1 : (Matrix.of fun (x : U) (g : G) => W (p x) g) *
      (Matrix.of fun (g : G) (y : U) => if p y = g then (1 : ℝ) else 0)
      = Matrix.of fun x y : U => W (p x) (p y) := by
    ext x y; simp [Matrix.mul_apply]
  have e2 : (Matrix.of fun (g : G) (y : U) => if p y = g then (1 : ℝ) else 0) *
      (Matrix.of fun (x : U) (g : G) => W (p x) g)
      = Matrix.of fun g k : G => (Fintype.card {x // p x = g} : ℝ) * W g k := by
    ext g k
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ => W g k)
      (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul,
      Fintype.card_subtype]
  rwa [e1, e2] at h

end BlowupThresholds.Net
