module

public import BlowupThresholds.Blow

@[expose] public section

/-! Theorem 3 of the paper. -/

open Matrix Polynomial Filter Topology

namespace BlowupThresholds.Main

/-- Connected weighted graph without loops. -/
structure IsGraph {V : Type} (w : V → V → ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  nonneg : ∀ x y, 0 ≤ w x y
  loopless : ∀ x, w x x = 0
  connected : ∀ x y, Relation.ReflTransGen (fun x y => 0 < w x y) x y

/-- The solution of `u' = -Lu - cu + u²`, `u(0) = a e_v`, exists for all times and tends to `0`. -/
def DiesOut {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (c : ℝ) (v : V) (a : ℝ) : Prop :=
  ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ (∀ T, Flow.IsSol w c T u) ∧
    ∀ x, Tendsto (fun t => u t x) atTop (𝓝 0)

/-- There is a time up to which no solution with `u(0) = a e_v` exists. -/
def BlowsUp {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (c : ℝ) (v : V) (a : ℝ) : Prop :=
  ∃ T > 0, ¬ ∃ u : ℝ → V → ℝ, u 0 = Pi.single v a ∧ Flow.IsSol w c T u

/-- Laplacian with the row and column of `v` deleted. -/
def del {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (v : V) :
    Matrix {x // x ≠ v} {x // x ≠ v} ℝ := (Net.lap w).submatrix Subtype.val Subtype.val

theorem den_exists : ∀ c : List (ℚ × ℚ), Cauer.Pos c →
    ∃ A : ℕ, 0 < A ∧ ∀ p ∈ c, ∃ n : ℕ, (n : ℚ) = A * p.1
  | [], _ => ⟨1, one_pos, by simp⟩
  | p :: c, h => by
    obtain ⟨A, hA, H⟩ := den_exists c fun q hq => h q (List.mem_cons_of_mem _ hq)
    have pp := (h p List.mem_cons_self).1
    refine ⟨A * p.1.den, Nat.mul_pos hA p.1.den_pos, ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨A * q.1.num.toNat, ?_⟩
      have h1 : ((q.1.num.toNat : ℕ) : ℚ) = q.1.num := by
        have : ((q.1.num.toNat : ℕ) : ℤ) = q.1.num := Int.toNat_of_nonneg (Rat.num_pos.2 pp).le
        exact_mod_cast this
      push_cast
      rw [h1, mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨n, hn⟩ := H q hq
      exact ⟨n * p.1.den, by push_cast; rw [hn]; ring⟩

theorem star_facts (s : List (ℚ × ℚ)) (h : Cauer.Pos s) :
    (Cauer.starPQ s).1.coeff 0 = 0 ∧ 0 < (Cauer.starPQ s).2.coeff 0 ∧
    (Cauer.starPQ s).1.coeff 1 = (s.map Prod.fst).sum * (Cauer.starPQ s).2.coeff 0 := by
  induction s with
  | nil => simp [Cauer.starPQ]
  | cons p s ih =>
    obtain ⟨N, μ⟩ := p
    obtain ⟨h1, h2, h3⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨_, hμ⟩ := h (N, μ) List.mem_cons_self
    simp only at hμ
    have e1 : (Cauer.starPQ ((N, μ) :: s)).1 = X * (Cauer.starPQ s).1 + C μ * (Cauer.starPQ s).1
        + C (N * μ) * (X * (Cauer.starPQ s).2) := by simp only [Cauer.starPQ]; ring
    have e2 : (Cauer.starPQ ((N, μ) :: s)).2 = X * (Cauer.starPQ s).2 + C μ * (Cauer.starPQ s).2 := by
      simp only [Cauer.starPQ]; ring
    have x1 : ∀ p : ℚ[X], (X * p).coeff 1 = p.coeff 0 := fun p => coeff_X_mul p 0
    have x0 : ∀ p : ℚ[X], (X * p).coeff 0 = 0 := fun p => by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; simp only [coeff_add, coeff_C_mul, x0, h1]; ring
    · rw [e2]; simp only [coeff_add, coeff_C_mul, x0, zero_add]; exact mul_pos hμ h2
    · rw [e1, e2]; simp only [coeff_add, coeff_C_mul, x0, x1, h1, h3, List.map_cons, List.sum_cons]
      ring

theorem same_total {s c : List (ℚ × ℚ)} (hs : Cauer.Pos s) (hc : Cauer.Pos c)
    (h : Cauer.Match s c) : (s.map Prod.fst).sum = (c.map Prod.fst).sum := by
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨_, s2, s3⟩ := star_facts s hs
  obtain ⟨_, _, _, _, _, c6⟩ := Cauer.chain_facts c hc
  rw [h1, h2, coeff_C_mul, coeff_C_mul, s3] at c6
  have : 0 < r * (Cauer.starPQ s).2.coeff 0 := mul_pos hr s2
  apply mul_right_cancel₀ this.ne'
  linarith

theorem sum_get (c : List (ℚ × ℚ)) : ∑ i : Fin c.length, (c.get i).1 = (c.map Prod.fst).sum := by
  induction c with
  | nil => simp
  | cons p c ih =>
    have : ∑ i : Fin (p :: c).length, ((p :: c).get i).1
        = p.1 + ∑ i : Fin c.length, (c.get i).1 := Fin.sum_univ_succ (n := c.length) _
    rw [this, ih]; simp

section graph
open Model
variable {n : ℕ} {ρ : Fin n → ℝ} {N : Fin n → Fin n → ℝ} {m : ℕ} {a : Fin n → ℕ} {D : ℝ}

theorem wt_ne {x y : Net.V (hubq m a)} (h : x.1 ≠ y.1) :
    Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D) x y = hubW ρ N x.1 y.1 := by
  rw [Net.wt, if_neg fun e => h (by rw [e]), Hub.fill, if_neg h]

theorem isGraph (hs : ∀ i j, N i j = N j i)
    (hW : ∀ g k, 0 ≤ Hub.fill (hubq m a) (hubW ρ N) D g k)
    (path : ∀ g : Fin (n + 2), g ≠ 0 → ∃ k, k ≠ g ∧ k.val < g.val ∧ 0 < hubq m a k ∧
      0 < hubW ρ N g k) :
    IsGraph (Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D)) := by
  have sy : ∀ x y, Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D) x y
      = Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D) y x := fun x y => by
    unfold Net.wt
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), Hub.fill_symm (hub_symm hs)]
  let r : Net.V (hubq m a) := ⟨0, ⟨0, by simp⟩⟩
  have toroot : ∀ k : ℕ, ∀ x : Net.V (hubq m a), x.1.val = k → Relation.ReflTransGen
      (fun x y => 0 < Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D) x y) x r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      by_cases h : x.1 = 0
      · have : x = r := by
          obtain ⟨g, i⟩ := x
          simp only at h
          subst h
          have : i = ⟨0, by simp⟩ := by
            apply Fin.ext
            have := i.2
            simp only [q0] at this
            simp only; omega
          rw [this]
        rw [this]
      · obtain ⟨g, h1, h2, h3, h4⟩ := path x.1 h
        have st : 0 < Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D) x ⟨g, ⟨0, h3⟩⟩ := by
          rw [wt_ne (by exact h1.symm)]; exact h4
        exact Relation.ReflTransGen.head st (ih g.val (by omega) ⟨g, ⟨0, h3⟩⟩ rfl)
  refine ⟨sy, fun x y => ?_, fun x => by simp [Net.wt], fun x y => ?_⟩
  · unfold Net.wt; split_ifs
    · exact le_rfl
    · exact hW _ _
  · refine (toroot _ x rfl).trans ?_
    have rev : ∀ {z}, Relation.ReflTransGen (fun x y => 0 < Net.wt (hubq m a)
        (Hub.fill (hubq m a) (hubW ρ N) D) x y) y z → Relation.ReflTransGen (fun x y =>
        0 < Net.wt (hubq m a) (Hub.fill (hubq m a) (hubW ρ N) D) x y) z y := by
      intro z h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact Relation.ReflTransGen.head (by rw [sy]; exact h) ih
    exact rev (toroot _ y rfl)

theorem card_V : (Fintype.card (Net.V (hubq m a)) : ℕ) = 1 + (m + ∑ i, a i) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

theorem deg_nonneg (h : ∀ g k, 0 ≤ hubW ρ N g k) (g) : 0 ≤ Hub.deg (hubq m a) (hubW ρ N) g :=
  Finset.sum_nonneg fun k _ => mul_nonneg (h g k) (Nat.cast_nonneg _)

end graph

/-- Theorem 3 for damping `1`. -/
theorem main_one (B : ℝ) : ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : DecidableEq X)
    (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (x₀ : X) (y₀ : Y) (a b : ℝ),
    IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (Net.lap wX).charpoly = (Net.lap wY).charpoly ∧
    (del wX x₀).charpoly = (del wY y₀).charpoly ∧
    0 < b ∧ B * b < a ∧
    (∀ a', 0 ≤ a' → a' ≤ a → DiesOut wX 1 x₀ a') ∧ ∀ b', b ≤ b' → BlowsUp wY 1 y₀ b' := by
  -- constants
  set B' := max B 1 with hB'
  have B1 : 1 ≤ B' := le_max_right _ _
  set b₀ : ℝ := 1 / (160 * B') with hb₀
  have b0 : 0 < b₀ := by positivity
  have b01 : b₀ < 1 := by rw [hb₀, div_lt_one (by positivity)]; linarith
  obtain ⟨l, b, hb0, hbl, hb⟩ := Cascade.ladder b0 b01
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; rw [hb0] at hbl; linarith
    · exact h
  obtain ⟨T, η, hη, hT, hstep⟩ := Cascade.stages l b hb
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < min (η / 3) 1 by positivity)
  obtain ⟨s, c, ls, lc, ps, pc, hmatch, hsep, hs1⟩ := Cauer.exists_pair
    (show 0 < ε by exact_mod_cast hε0) l
  subst lc
  set Cc : ℝ := 1 + 3 / η + 2 / (b c.length - 1) with hCc
  have hb1 : 0 < b c.length - 1 := by linarith
  have t1 : 0 < 3 / η := by positivity
  have t2 : 0 < 2 / (b c.length - 1) := by positivity
  -- speed
  obtain ⟨R, hR, hRC⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i < c.length, Cc ≤ Blow.cp R c i := by
    have nn : ∀ i : Fin c.length, 0 ≤ Cc * (c.get i).1 / (c.get i).2 := fun i => by
      have := Model.posS pc i; have := Model.posk pc i; positivity
    refine ⟨1 + ∑ i : Fin c.length, Cc * (c.get i).1 / (c.get i).2, by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => nn i
      linarith, ?_⟩
    intro i hi
    have p1 := Model.posS pc ⟨i, hi⟩
    have p2 := Model.posk pc ⟨i, hi⟩
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => nn i)
      (Finset.mem_univ (⟨i, hi⟩ : Fin c.length))
    rw [Blow.cp, dif_pos hi]
    calc Cc = Cc * (c.get ⟨i, hi⟩).1 / (c.get ⟨i, hi⟩).2
          * (((c.get ⟨i, hi⟩).2 : ℝ) / (c.get ⟨i, hi⟩).1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- integers
  obtain ⟨A, hA, hAc⟩ := den_exists c pc
  choose aY haY' using fun i : Fin c.length => hAc (c.get i) (List.get_mem c i)
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have haY : ∀ j, (aY j : ℝ) = (A : ℝ) * (c.get j).1 := fun j => by exact_mod_cast haY' j
  let aX : Fin s.length → ℕ := fun _ => A
  have haX : ∀ j, (aX j : ℝ) = (A : ℝ) * (s.get j).1 := fun j => by
    rw [hs1 _ (List.get_mem s j)]; simp [aX]
  have aYp : ∀ i, 0 < aY i := fun i => by
    have : (0 : ℝ) < aY i := by rw [haY]; exact mul_pos hA' (Model.posS pc i)
    exact_mod_cast this
  have ρXp : ∀ j, 0 < Model.ρX R s j := fun j => mul_pos hR (Model.posk ps j)
  have ρYn : ∀ j, 0 ≤ Model.ρY R c j := fun j => by
    unfold Model.ρY
    have := Model.posS pc j; have := Model.posk pc j
    split_ifs <;> positivity
  have NYn : ∀ i j, 0 ≤ Model.NY R A c i j := fun i j => by
    unfold Model.NY
    have := Model.posS pc j; have := Model.posk pc j
    have := Model.posS pc i; have := Model.posk pc i
    split_ifs <;> positivity
  -- reservoir
  obtain ⟨m, hm⟩ := exists_nat_ge ((1 + ∑ j, Model.ρY R c j * aY j) / η
    + (2 + 2 * Blow.cp R c 0) / η
    + (20 * (∑ j, Model.ρX R s j * aX j * Model.ρX R s j) + 100))
  have u1 : 0 ≤ (1 + ∑ j, Model.ρY R c j * (aY j : ℝ)) / η := div_nonneg (by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (ρYn j) (Nat.cast_nonneg (α := ℝ) (aY j))
    linarith) hη.le
  have u2 : 0 ≤ (2 + 2 * Blow.cp R c 0) / η := div_nonneg (by linarith [hRC 0 hl]) hη.le
  have u3 : 0 ≤ ∑ j, Model.ρX R s j * (aX j : ℝ) * Model.ρX R s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (ρXp j).le (Nat.cast_nonneg _)) (ρXp j).le
  have hm1 : (100 : ℝ) ≤ m := by linarith
  have hmp : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  -- the graphs
  set qX := Model.hubq m aX with hqX
  set qY := Model.hubq m aY with hqY
  set WX := Model.hubW (Model.ρX R s) (fun _ _ => 0) with hWX
  set WY := Model.hubW (Model.ρY R c) (Model.NY R A c) with hWY
  have wXn : ∀ g k, 0 ≤ WX g k := Model.hub_nonneg (fun i => (ρXp i).le) fun _ _ => le_rfl
  have wYn : ∀ g k, 0 ≤ WY g k := Model.hub_nonneg ρYn NYn
  have wXs : ∀ g k, WX g k = WX k g := Model.hub_symm fun _ _ => rfl
  have wYs : ∀ g k, WY g k = WY k g := Model.hub_symm (Model.NY_symm R A c)
  have qXp : ∀ g, 0 < qX g := Model.hubq_pos hmp fun _ => hA
  have qYp : ∀ g, 0 < qY g := Model.hubq_pos hmp aYp
  set D : ℝ := 1 + ∑ g, Hub.deg qX WX g + ∑ g, Hub.deg qY WY g with hD
  have sX : 0 ≤ ∑ g, Hub.deg qX WX g := Finset.sum_nonneg fun g _ => deg_nonneg wXn g
  have sY : 0 ≤ ∑ g, Hub.deg qY WY g := Finset.sum_nonneg fun g _ => deg_nonneg wYn g
  have dX : ∀ g, Hub.deg qX WX g ≤ D := fun g => by
    have := Finset.single_le_sum (f := fun g => Hub.deg qX WX g) (fun g _ => deg_nonneg wXn g)
      (Finset.mem_univ g)
    linarith
  have dY : ∀ g, Hub.deg qY WY g ≤ D := fun g => by
    have := Finset.single_le_sum (f := fun g => Hub.deg qY WY g) (fun g _ => deg_nonneg wYn g)
      (Finset.mem_univ g)
    linarith
  have Dp : 0 < D := by linarith
  have fX : ∀ g k, 0 ≤ Hub.fill qX WX D g k := Hub.fill_nonneg wXn dX
  have fY : ∀ g k, 0 ≤ Hub.fill qY WY D g k := Hub.fill_nonneg wYn dY
  let rX : Fin (qX 0) := ⟨0, by simp [hqX]⟩
  let rY : Fin (qY 0) := ⟨0, by simp [hqY]⟩
  have card : Fintype.card (Net.V qX) = Fintype.card (Net.V qY) := by
    rw [card_V, card_V]
    congr 2
    have h1 : ((∑ i, aX i : ℕ) : ℚ) = ((∑ i, aY i : ℕ) : ℚ) := by
      push_cast
      have e1 : ∑ i, (aX i : ℚ) = A * ∑ i : Fin s.length, (s.get i).1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hs1 _ (List.get_mem s j)]; simp [aX]
      have e2 : ∑ i, (aY i : ℚ) = A * ∑ i : Fin c.length, (c.get i).1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => haY' j
      rw [e1, e2, sum_get, sum_get, same_total ps pc hmatch]
    exact_mod_cast h1
  -- determinants
  obtain ⟨r, hr, m1, m2⟩ := hmatch
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set Pr : ℝ := (c.map fun p => (p.1 : ℝ)).prod with hPr
  have Prp : 0 < Pr := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact_mod_cast (pc p hp).1
  have dets : ∀ σ : ℝ, 0 < σ →
      (Hub.K qY WY (R * σ)).det * Pr = r * (Hub.K qX WX (R * σ)).det ∧
      ((Hub.K qY WY (R * σ)).submatrix Fin.succ Fin.succ).det * Pr
        = r * ((Hub.K qX WX (R * σ)).submatrix Fin.succ Fin.succ).det := by
    intro σ hσ
    obtain ⟨x1, x2⟩ := Model.star_det ps (A := A) hR hσ haX m
    obtain ⟨y1, y2⟩ := Model.chain_det pc hR hA' hσ haY m
    obtain ⟨qc, _⟩ := Dets.chain_solve c hσ pc
    have eQ : Dets.Qe Cauer.chainPQ c σ = r * Dets.Qe Cauer.starPQ s σ := by
      simp [Dets.Qe, m2]
    have eP : Dets.Pe Cauer.chainPQ c σ = r * Dets.Pe Cauer.starPQ s σ := by
      simp [Dets.Pe, m1]
    have qs : 0 < Dets.Qe Cauer.starPQ s σ := by
      rw [eQ] at qc; exact pos_of_mul_pos_right qc hr'.le
    rw [eQ, eP] at y2
    rw [eQ] at y1
    have pw : R ^ s.length = R ^ c.length := by rw [ls]
    rw [pw] at x1 x2
    constructor
    · apply mul_right_cancel₀ (mul_pos hr' qs).ne'
      linear_combination y2 - r ^ 2 * x2
    · rw [x1]; linear_combination y1
  have specL : (Net.lap (Net.wt qX (Hub.fill qX WX D))).charpoly
      = (Net.lap (Net.wt qY (Hub.fill qY WY D))).charpoly := by
    apply Hub.poly_eq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _) (a := r) (b := Pr) hr'.ne'
    intro t ht
    have e : R * (t / R) = t := by field_simp
    obtain ⟨d1, _⟩ := dets (t / R) (by positivity)
    rw [e] at d1
    have hX := Hub.lap_eval (D := D) wXs qXp t
    have hY := Hub.lap_eval (D := D) wYs qYp t
    have pw : (t + D) ^ (s.length + 1 + 1) = (t + D) ^ (c.length + 1 + 1) := by rw [ls]
    rw [card, pw] at hX
    have p0 : (t + D) ^ (c.length + 1 + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ p0
    linear_combination (r : ℝ) * hX - Pr * hY - ((-1) ^ Fintype.card (Net.V qY)
      * (t + D) ^ Fintype.card (Net.V qY)) * d1
  have specD : (del (Net.wt qX (Hub.fill qX WX D)) ⟨0, rX⟩).charpoly
      = (del (Net.wt qY (Hub.fill qY WY D)) ⟨0, rY⟩).charpoly := by
    apply Hub.poly_eq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _) (a := r) (b := Pr) hr'.ne'
    intro t ht
    have e : R * (t / R) = t := by field_simp
    obtain ⟨_, d1⟩ := dets (t / R) (by positivity)
    rw [e] at d1
    have tD : t + D ≠ 0 := by positivity
    have hX := Hub.root_eval (D := D) wXs qXp rfl rX tD
    have hY := Hub.root_eval (D := D) wYs qYp rfl rY tD
    have pw : (t + D) ^ (s.length + 1) = (t + D) ^ (c.length + 1) := by rw [ls]
    rw [card, pw] at hX
    have p0 : (t + D) ^ (c.length + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ p0
    unfold del
    linear_combination (r : ℝ) * hX - Pr * hY - ((-1) ^ (Fintype.card (Net.V qY) - 1)
      * (t + D) ^ (Fintype.card (Net.V qY) - 1)) * d1
  have cp0 := hRC
  refine ⟨Net.V qX, Net.V qY, inferInstance, inferInstance, inferInstance, inferInstance,
    Net.wt qX (Hub.fill qX WX D), Net.wt qY (Hub.fill qY WY D), ⟨0, rX⟩, ⟨0, rY⟩,
    (m : ℝ) / 80, b 0 * m, ?_, ?_, card, specL, specD, ?_, ?_, ?_, ?_⟩
  · apply isGraph (fun _ _ => rfl) fX
    refine Model.cases2 (fun h => absurd rfl h) (fun _ => ⟨0, ?_⟩) fun i _ => ⟨0, ?_⟩
    · exact ⟨(Fin.succ_ne_zero 0).symm, by simp, by simp, by simp⟩
    · exact ⟨(Fin.succ_ne_zero _).symm, by simp, by simp, by simpa using ρXp i⟩
  · apply isGraph (Model.NY_symm R A c) fY
    refine Model.cases2 (fun h => absurd rfl h) (fun _ => ⟨0, ?_⟩) fun i _ => ?_
    · exact ⟨(Fin.succ_ne_zero 0).symm, by simp, by simp, by simp⟩
    · have p1 := Model.posS pc i
      have p2 := Model.posk pc i
      by_cases h : (i : ℕ) = 0
      · refine ⟨0, (Fin.succ_ne_zero _).symm, by simp, by simp, ?_⟩
        rw [Model.w20, Model.ρY, if_pos h]; positivity
      · have hi := i.2
        let j : Fin c.length := ⟨i - 1, by omega⟩
        have p3 := Model.posS pc j
        refine ⟨j.succ.succ, fun e => ?_, ?_, by simpa using aYp j, ?_⟩
        · have := congrArg Fin.val (Fin.succ_injective _ (Fin.succ_injective _ e))
          simp only [j] at this; omega
        · simp only [Fin.val_succ, j]; omega
        · rw [Model.w2, Model.NY, if_neg (by simp only [j]; omega),
            if_pos (by simp only [j]; omega)]
          positivity
  · rw [hb0]; positivity
  · rw [hb0]
    have : B * (b₀ * m) ≤ m / 160 := by
      calc B * (b₀ * m) ≤ B' * (b₀ * m) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = m / 160 := by rw [hb₀]; field_simp
    linarith
  · intro a' h0 h1
    obtain ⟨z, z0, z1, z2⟩ := Star.star_survives (fun i => (ρXp i).le) fX
      (by linarith) h0 h1
    refine ⟨fun t x => z t x.1, ?_, fun T => Net.lift (z1 T), fun x => z2 x.1⟩
    funext x
    show z 0 x.1 = _
    rw [z0]
    obtain ⟨g, i⟩ := x
    by_cases hg : g = 0
    · subst hg
      have : i = rX := by
        apply Fin.ext; have h1 := i.2; have h2 := rX.2
        have : qX 0 = 1 := rfl
        omega
      subst this
      rw [Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne (fun e => hg (congrArg Sigma.fst e))]
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hg
      rfl
  · have εη : (ε : ℝ) ≤ η / 3 := hε.le.trans (min_le_left _ _)
    have ε1 : (ε : ℝ) ≤ 1 := hε.le.trans (min_le_right _ _)
    obtain ⟨E, hE, H⟩ := Blow.chain_blow pc hl hR hA' haY hsep (b := b) (T := T) (η := η) (C := Cc)
      (D := D) (m := m) hη εη ε1 hε0 (by linarith)
      (by
        have : η * (3 / η) = 3 := by field_simp
        nlinarith)
      (by
        have : (b c.length - 1) * (2 / (b c.length - 1)) = 2 := by field_simp
        nlinarith)
      hbl hRC hT hstep
      (by
        intro i hi
        rcases Nat.lt_or_ge i c.length with h | h
        · exact (hb i h).1
        · obtain rfl : i = c.length := by omega
          linarith)
      hmp
      (by
        have : (1 + ∑ j, Model.ρY R c j * (aY j : ℝ)) / η ≤ m := by linarith
        rw [div_le_iff₀ hη] at this; linarith)
      (by
        have : (2 + 2 * Blow.cp R c 0) / η ≤ m := by linarith
        rw [div_le_iff₀ hη] at this; linarith)
      fY
    exact fun b' hb' => ⟨E, hE, H b' hb' rY⟩

section scaling
variable {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

theorem scale {k d T : ℝ} (hk : 0 < k) {u : ℝ → V → ℝ} (h : Flow.IsSol w d T u) :
    Flow.IsSol (fun x y => k * w x y) (k * d) (T / k) fun t x => k * u (k * t) x := by
  have mem : ∀ t, t ≤ T / k → k * t ≤ T := fun t ht => by
    rw [le_div_iff₀ hk] at ht; linarith
  intro x
  refine ⟨continuousOn_const.mul ((h x).1.comp (by fun_prop) fun t ht =>
    ⟨mul_nonneg hk.le ht.1, mem t ht.2⟩), fun t ht => ?_⟩
  have m : k * t ∈ Set.Ioo 0 T := ⟨mul_pos hk ht.1, by
    have := ht.2; rw [lt_div_iff₀ hk] at this; linarith⟩
  have h1 := (((h x).2 _ m).comp t ((hasDerivAt_id t).const_mul k)).const_mul k
  have e : Flow.rhs (fun x y => k * w x y) (k * d) (fun x => k * u (k * t) x) x
      = k * (Flow.rhs w d (u (k * t)) x * (k * 1)) := by
    unfold Flow.rhs
    have : ∑ y, k * w x y * (k * u (k * t) y - k * u (k * t) x)
        = k * k * ∑ y, w x y * (u (k * t) y - u (k * t) x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this]; ring
  rw [e]; exact h1

theorem single_smul (k a : ℝ) (v x : V) :
    k * (Pi.single v a : V → ℝ) x = (Pi.single v (k * a) : V → ℝ) x := by
  by_cases h : x = v
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem lap_scale (k : ℝ) : Net.lap (fun x y => k * w x y) = k • Net.lap w := by
  ext x y
  simp only [Net.lap, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    smul_eq_mul]
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · ring

theorem eval_smul {U : Type*} [Fintype U] [DecidableEq U] {k : ℝ} (hk : k ≠ 0)
    (A : Matrix U U ℝ) (t : ℝ) :
    (k • A).charpoly.eval t = k ^ Fintype.card U * A.charpoly.eval (t / k) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_smul]
  congr 1
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs
  · field_simp
  · ring

theorem charpoly_smul {U U' : Type*} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
    {k : ℝ} (hk : k ≠ 0) {A : Matrix U U ℝ} {A' : Matrix U' U' ℝ}
    (hc : Fintype.card U = Fintype.card U') (h : A.charpoly = A'.charpoly) :
    (k • A).charpoly = (k • A').charpoly := by
  apply Polynomial.funext
  intro t
  rw [eval_smul hk, eval_smul hk, h, hc]

end scaling

/-- **Theorem 3.** For every damping `c > 0` and every `B` there are two connected weighted graphs
with the same number of vertices, the same Laplacian spectrum and the same spectrum after the row
and column of the root are deleted, such that every disturbance of the first root up to size `a`
dies out, every disturbance of the second root of size at least `b` blows up, and `a > B b`. -/
theorem main {c : ℝ} (hc : 0 < c) (B : ℝ) : ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : DecidableEq X) (_ : DecidableEq Y) (wX : X → X → ℝ) (wY : Y → Y → ℝ) (x₀ : X) (y₀ : Y)
    (a b : ℝ), IsGraph wX ∧ IsGraph wY ∧ Fintype.card X = Fintype.card Y ∧
    (Net.lap wX).charpoly = (Net.lap wY).charpoly ∧
    (del wX x₀).charpoly = (del wY y₀).charpoly ∧
    0 < b ∧ B * b < a ∧
    (∀ a', 0 ≤ a' → a' ≤ a → DiesOut wX c x₀ a') ∧ ∀ b', b ≤ b' → BlowsUp wY c y₀ b' := by
  obtain ⟨X, Y, _, _, _, _, wX, wY, x₀, y₀, a, b, gX, gY, card, s1, s2, b0, ab, hX, hY⟩ := main_one B
  have gr : ∀ {V : Type} {w : V → V → ℝ}, IsGraph w → IsGraph fun x y => c * w x y := fun g =>
    ⟨fun x y => by rw [g.symm], fun x y => mul_nonneg hc.le (g.nonneg x y),
      fun x => by rw [g.loopless, mul_zero],
      fun x y => Relation.ReflTransGen.mono (fun _ _ h => mul_pos hc h) _ _ (g.connected x y)⟩
  refine ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x y => c * wX x y, fun x y => c * wY x y, x₀, y₀, c * a, c * b, gr gX, gr gY, card,
    ?_, ?_, mul_pos hc b0, ?_, ?_, ?_⟩
  · rw [lap_scale, lap_scale]; exact charpoly_smul hc.ne' card s1
  · have e : ∀ {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (v : V),
        del (fun x y => c * w x y) v = c • del w v := fun w v => by
      unfold del; rw [lap_scale]; rfl
    rw [e, e]
    refine charpoly_smul hc.ne' ?_ s2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_subtype_eq, card]
  · have := mul_lt_mul_of_pos_left ab hc
    linarith
  · intro a' h0 h1
    obtain ⟨u, u0, u1, u2⟩ := hX (a' / c) (div_nonneg h0 hc.le)
      (by rw [div_le_iff₀ hc]; linarith)
    refine ⟨fun t x => c * u (c * t) x, ?_, fun T => ?_, fun x => ?_⟩
    · funext x
      show c * u (c * 0) x = _
      rw [mul_zero, u0, single_smul, mul_div_cancel₀ _ hc.ne']
    · have := scale hc (u1 (T * c))
      rwa [mul_one, mul_div_assoc, div_self hc.ne', mul_one] at this
    · have := ((u2 x).comp (tendsto_id.const_mul_atTop hc)).const_mul c
      simpa using this
  · intro b' hb'
    obtain ⟨T, hT, H⟩ := hY (b' / c) (by rw [le_div_iff₀ hc]; linarith)
    refine ⟨T / c, div_pos hT hc, ?_⟩
    rintro ⟨u, u0, u1⟩
    apply H
    have hk : 0 < 1 / c := by positivity
    refine ⟨fun t x => 1 / c * u (1 / c * t) x, ?_, ?_⟩
    · funext x
      show 1 / c * u (1 / c * 0) x = _
      rw [mul_zero, u0, single_smul]
      congr 1; ring
    · have := scale hk u1
      have e1 : (fun x y => 1 / c * (c * wY x y)) = wY := by
        funext x y; field_simp
      have e2 : 1 / c * c = 1 := by field_simp
      have e3 : T / c / (1 / c) = T := by field_simp
      rwa [e1, e2, e3] at this

end BlowupThresholds.Main
