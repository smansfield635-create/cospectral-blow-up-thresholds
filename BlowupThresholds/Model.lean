module

public import BlowupThresholds.Hub

@[expose] public section

/-! The star and the chain as graphs, and their determinants. -/

open Matrix

namespace BlowupThresholds.Model

variable {n : ℕ}

/-- Root `0`, reservoir `1`, further groups `i + 2`. -/
def hubW (ρ : Fin n → ℝ) (N : Fin n → Fin n → ℝ) : Fin (n + 2) → Fin (n + 2) → ℝ :=
  Fin.cons (Fin.cons 0 (Fin.cons 1 ρ))
    (Fin.cons (Fin.cons 1 fun _ => 0) fun i => Fin.cons (ρ i) (Fin.cons 0 (N i)))

def hubq (m : ℕ) (a : Fin n → ℕ) : Fin (n + 2) → ℕ := Fin.cons 1 (Fin.cons m a)

section
variable (ρ : Fin n → ℝ) (N : Fin n → Fin n → ℝ) (m : ℕ) (a : Fin n → ℕ) (i j : Fin n)
@[simp] theorem w00 : hubW ρ N 0 0 = 0 := rfl
@[simp] theorem w01 : hubW ρ N 0 1 = 1 := rfl
@[simp] theorem w0 : hubW ρ N 0 j.succ.succ = ρ j := rfl
@[simp] theorem w10 : hubW ρ N 1 0 = 1 := rfl
@[simp] theorem w11 : hubW ρ N 1 1 = 0 := rfl
@[simp] theorem w1 : hubW ρ N 1 j.succ.succ = 0 := rfl
@[simp] theorem w20 : hubW ρ N i.succ.succ 0 = ρ i := rfl
@[simp] theorem w21 : hubW ρ N i.succ.succ 1 = 0 := rfl
@[simp] theorem w2 : hubW ρ N i.succ.succ j.succ.succ = N i j := rfl
@[simp] theorem q0 : hubq m a 0 = 1 := rfl
@[simp] theorem q1 : hubq m a 1 = m := rfl
@[simp] theorem q2 : hubq m a i.succ.succ = a i := rfl
end

theorem cases2 {P : Fin (n + 2) → Prop} (h0 : P 0) (h1 : P 1) (h2 : ∀ i : Fin n, P i.succ.succ) :
    ∀ g, P g := fun g => Fin.cases h0 (fun g => Fin.cases h1 h2 g) g

theorem sum2 (f : Fin (n + 2) → ℝ) : ∑ g, f g = f 0 + (f 1 + ∑ i : Fin n, f i.succ.succ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; rfl

variable {ρ : Fin n → ℝ} {N : Fin n → Fin n → ℝ} {m : ℕ} {a : Fin n → ℕ}

theorem hub_symm (h : ∀ i j, N i j = N j i) : ∀ g k, hubW ρ N g k = hubW ρ N k g := by
  refine cases2 (cases2 rfl rfl fun j => rfl) (cases2 rfl rfl fun j => rfl) fun i => ?_
  exact cases2 rfl rfl fun j => h i j

theorem hub_nonneg (h0 : ∀ i, 0 ≤ ρ i) (h : ∀ i j, 0 ≤ N i j) : ∀ g k, 0 ≤ hubW ρ N g k := by
  refine cases2 (cases2 (by simp) (by simp) fun j => by simp [h0])
    (cases2 (by simp) (by simp) fun j => by simp) fun i => ?_
  exact cases2 (by simp [h0]) (by simp) fun j => by simp [h]

theorem hubq_pos (hm : 0 < m) (ha : ∀ i, 0 < a i) : ∀ g, 0 < hubq m a g :=
  cases2 (by simp) (by simpa) fun i => by simpa using ha i

theorem deg_eq {q : Fin (n + 1) → ℕ} {W : Fin (n + 1) → Fin (n + 1) → ℝ} {g} (h : W g g = 0) :
    Hub.deg q W g = ∑ k, Net.M q W g k := by
  rw [Hub.deg, ← Finset.add_sum_erase _ _ (Finset.mem_univ g), Net.M, h, zero_mul, zero_add]

theorem deg0 : Hub.deg (hubq m a) (hubW ρ N) 0 = m + ∑ j, ρ j * a j := by
  rw [deg_eq rfl, sum2]; simp [Net.M]

theorem deg1 : Hub.deg (hubq m a) (hubW ρ N) 1 = 1 := by
  rw [deg_eq rfl, sum2]; simp [Net.M]

theorem deg2 (h : ∀ i, N i i = 0) (i : Fin n) :
    Hub.deg (hubq m a) (hubW ρ N) i.succ.succ = ρ i + ∑ j, N i j * a j := by
  rw [deg_eq (by simp [h]), sum2]; simp [Net.M]

theorem K_off {q : Fin (n + 1) → ℕ} {W : Fin (n + 1) → Fin (n + 1) → ℝ} {s : ℝ} {g k}
    (h : g ≠ k) : Hub.K q W s g k = -Net.M q W g k := by simp [Hub.K, h]

/-- The determinants for a general hub. -/
theorem hub_det (hN : ∀ i, N i i = 0) {s : ℝ} (hs : 0 < s) {x : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, B i j = if i = j then s + (ρ i + ∑ j, N i j * a j) else -(N i j * a j))
    (hx : ∀ i, ∑ j, B i j * x j = ρ i) :
    ((Hub.K (hubq m a) (hubW ρ N) s).submatrix Fin.succ Fin.succ).det = (s + 1) * B.det ∧
    (Hub.K (hubq m a) (hubW ρ N) s).det
      = (s + (m + ∑ j, ρ j * a j) - m / (s + 1) - ∑ j, ρ j * a j * x j) * ((s + 1) * B.det) := by
  have ne01 : (0 : Fin (n + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
  have ne0 : ∀ i : Fin n, (0 : Fin (n + 2)) ≠ i.succ.succ := fun i => (Fin.succ_ne_zero _).symm
  have ne1 : ∀ i : Fin n, (1 : Fin (n + 2)) ≠ i.succ.succ := fun i h =>
    (Fin.succ_ne_zero i) (Fin.succ_injective _ (show Fin.succ (0 : Fin (n + 1)) = _ from h)).symm
  apply Hub.hub (Hub.K (hubq m a) (hubW ρ N) s) hs (ρ := fun j => ρ j * a j) (τ := ρ) (N := B)
  · simp [Hub.K, deg0]
  · rw [K_off ne01]; simp [Net.M]
  · intro j; rw [K_off (ne0 j)]; simp [Net.M]
  · rw [K_off ne01.symm]; simp [Net.M]
  · simp [Hub.K, deg1]
  · intro j; rw [K_off (ne1 j)]; simp [Net.M]
  · intro i; rw [K_off (ne0 i).symm]; simp [Net.M]
  · intro i; rw [K_off (ne1 i).symm]; simp [Net.M]
  · intro i j
    rw [hB]
    by_cases h : i = j
    · subst h; simp [Hub.K, deg2 hN]
    · have : i.succ.succ ≠ j.succ.succ := fun e =>
        h (Fin.succ_injective _ (Fin.succ_injective _ e))
      rw [K_off this, if_neg h]; simp [Net.M]
  · exact hx

/-! The star. -/

noncomputable def ρX (R : ℝ) (s : List (ℚ × ℚ)) (j : Fin s.length) : ℝ := R * (s.get j).2

theorem star_det {s : List (ℚ × ℚ)} (hs : Cauer.Pos s) {R A σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {a : Fin s.length → ℕ} (ha : ∀ j, (a j : ℝ) = A * (s.get j).1) (m : ℕ) :
    ((Hub.K (hubq m a) (hubW (ρX R s) fun _ _ => 0) (R * σ)).submatrix Fin.succ Fin.succ).det
      = (R * σ + 1) * (R ^ s.length * Dets.Qe Cauer.starPQ s σ) ∧
    (Hub.K (hubq m a) (hubW (ρX R s) fun _ _ => 0) (R * σ)).det * Dets.Qe Cauer.starPQ s σ
      = ((R * σ + m - m / (R * σ + 1)) * Dets.Qe Cauer.starPQ s σ
          + R * A * Dets.Pe Cauer.starPQ s σ)
        * ((R * σ + 1) * (R ^ s.length * Dets.Qe Cauer.starPQ s σ)) := by
  obtain ⟨h1, h2⟩ := Dets.star_solve s hσ hs
  have mp : ∀ j : Fin s.length, (0 : ℝ) < σ + (s.get j).2 := fun j => by
    have : (0 : ℝ) < (s.get j).2 := by exact_mod_cast (hs _ (List.get_mem s j)).2
    positivity
  obtain ⟨g1, g2⟩ := hub_det (ρ := ρX R s) (N := fun _ _ => 0) (m := m) (a := a) (fun _ => rfl)
    (mul_pos hR hσ) (x := fun j => ((s.get j).2 : ℝ) / (σ + (s.get j).2))
    (B := Matrix.diagonal fun j => R * (σ + (s.get j).2))
    (by intro i j; rw [Matrix.diagonal_apply]; split_ifs <;> simp [ρX]; ring)
    (by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, ρX]
        have := (mp i).ne'
        field_simp
      · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
      · simp)
  have d : (Matrix.diagonal fun j => R * (σ + ((s.get j).2 : ℝ))).det
      = R ^ s.length * Dets.Qe Cauer.starPQ s σ := by
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, h1]; simp
  rw [d] at g1 g2
  refine ⟨g1, ?_⟩
  have e1 : ∑ j, ρX R s j * a j = R * A * ∑ j : Fin s.length, ((s.get j).1 : ℝ) * (s.get j).2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [ha, ρX]; ring
  have e2 : ∑ j, ρX R s j * a j * (((s.get j).2 : ℝ) / (σ + (s.get j).2))
      = R * A * ∑ j : Fin s.length,
        ((s.get j).1 : ℝ) * (s.get j).2 * ((s.get j).2 / (σ + (s.get j).2)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [ha, ρX]; ring
  rw [g2, e1, e2, ← h2]
  ring

/-! The chain. -/

noncomputable def ρY (R : ℝ) (c : List (ℚ × ℚ)) (j : Fin c.length) : ℝ :=
  if (j : ℕ) = 0 then R * ((c.get j).2 / (c.get j).1) else 0

noncomputable def NY (R A : ℝ) (c : List (ℚ × ℚ)) (i j : Fin c.length) : ℝ :=
  if (i : ℕ) + 1 = j then R * (c.get j).2 / ((c.get i).1 * (A * (c.get j).1))
  else if (j : ℕ) + 1 = i then R * (c.get i).2 / ((c.get i).1 * (A * (c.get j).1)) else 0

theorem NY_symm (R A : ℝ) (c : List (ℚ × ℚ)) (i j) : NY R A c i j = NY R A c j i := by
  unfold NY
  split_ifs <;> first | omega | (congr 1; ring) | rfl

theorem sum_ite_val {n : ℕ} (k : ℕ) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) = k then f j else 0) = if h : k < n then f ⟨k, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e)
    · simp
  · apply Finset.sum_eq_zero
    intro j _; rw [if_neg]; intro e; exact h (e ▸ j.2)

theorem hd_drop (c : List (ℚ × ℚ)) (i : ℕ) :
    Dets.hd (c.drop i) = if h : i < c.length then ((c.get ⟨i, h⟩).2 : ℝ) else 0 := by
  unfold Dets.hd
  split_ifs with h
  · simp [List.getD, h]
  · simp [List.getD, List.getElem?_eq_none (not_lt.1 h)]

section
variable {R A : ℝ} {c : List (ℚ × ℚ)} {a : Fin c.length → ℕ}

theorem posS (hc : Cauer.Pos c) (i : Fin c.length) : (0 : ℝ) < (c.get i).1 := by
  exact_mod_cast (hc _ (List.get_mem c i)).1
theorem posk (hc : Cauer.Pos c) (i : Fin c.length) : (0 : ℝ) < (c.get i).2 := by
  exact_mod_cast (hc _ (List.get_mem c i)).2

theorem NY_a (hc : Cauer.Pos c) (hA : 0 < A) (ha : ∀ j, (a j : ℝ) = A * (c.get j).1) (i j) :
    NY R A c i j * a j = if (i : ℕ) + 1 = j then R * ((c.get j).2 / (c.get i).1)
      else if (j : ℕ) + 1 = i then R * ((c.get i).2 / (c.get i).1) else 0 := by
  have h1 := (posS hc i).ne'
  have h2 := (posS hc j).ne'
  rw [ha]; unfold NY
  split_ifs
  · field_simp
  · field_simp
  · simp

/-- Total weight of a level. -/
theorem lev_deg (hc : Cauer.Pos c) (hA : 0 < A) (ha : ∀ j, (a j : ℝ) = A * (c.get j).1)
    (i : Fin c.length) : ρY R c i + ∑ j, NY R A c i j * a j
      = R * ((c.get i).2 / (c.get i).1 + Dets.hd (c.drop (i + 1)) / (c.get i).1) := by
  have e : ∑ j, NY R A c i j * a j
      = ∑ j : Fin c.length, (if (j : ℕ) = i + 1 then R * (((c.get j).2 : ℝ) / (c.get i).1) else 0)
        + ∑ j : Fin c.length, (if (j : ℕ) = i - 1 then
          (if (i : ℕ) = 0 then 0 else R * (((c.get i).2 : ℝ) / (c.get i).1)) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [NY_a hc hA ha]
    by_cases h1 : (i : ℕ) + 1 = j
    · rw [if_pos h1, if_pos h1.symm, if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg (Ne.symm h1)]
      by_cases h2 : (j : ℕ) + 1 = i
      · rw [if_pos h2, if_pos (by omega), if_neg (by omega)]; ring
      · rw [if_neg h2]
        split_ifs <;> first | omega | ring
  rw [e, sum_ite_val, sum_ite_val, hd_drop, dif_pos (by omega : (i : ℕ) - 1 < c.length), ρY]
  split_ifs <;> ring

theorem chain_det (hc : Cauer.Pos c) {σ : ℝ} (hR : 0 < R) (hA : 0 < A) (hσ : 0 < σ)
    (ha : ∀ j, (a j : ℝ) = A * (c.get j).1) (m : ℕ) :
    ((Hub.K (hubq m a) (hubW (ρY R c) (NY R A c)) (R * σ)).submatrix Fin.succ Fin.succ).det
        * (c.map fun p => (p.1 : ℝ)).prod
      = (R * σ + 1) * (R ^ c.length * Dets.Qe Cauer.chainPQ c σ) ∧
    (Hub.K (hubq m a) (hubW (ρY R c) (NY R A c)) (R * σ)).det * Dets.Qe Cauer.chainPQ c σ
        * (c.map fun p => (p.1 : ℝ)).prod
      = ((R * σ + m - m / (R * σ + 1)) * Dets.Qe Cauer.chainPQ c σ
          + R * A * Dets.Pe Cauer.chainPQ c σ)
        * ((R * σ + 1) * (R ^ c.length * Dets.Qe Cauer.chainPQ c σ)) := by
  obtain ⟨_, _, x, h1, h2, h3⟩ := Dets.chain_solve c hσ hc
  obtain ⟨g1, g2⟩ := hub_det (ρ := ρY R c) (N := NY R A c) (m := m) (a := a)
    (fun i => by simp [NY]) (mul_pos hR hσ) (x := x) (B := R • Dets.chM c σ)
    (by
      intro i j
      rw [lev_deg hc hA ha, NY_a hc hA ha, Matrix.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp [Dets.chM]; ring
      · rw [if_neg h]
        by_cases e1 : (i : ℕ) + 1 = j
        · rw [if_pos e1, Dets.chM_hi e1]; ring
        · rw [if_neg e1]
          by_cases e2 : (j : ℕ) + 1 = i
          · rw [if_pos e2, Dets.chM_lo e2]; ring
          · rw [if_neg e2, Dets.chM_off h e2 e1]; ring)
    (by
      intro i
      have : ∑ j, (R • Dets.chM c σ) i j * x j = R * ∑ j, Dets.chM c σ i j * x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
      rw [this, h1, ρY]
      split_ifs <;> simp)
  have d : (R • Dets.chM c σ).det * (c.map fun p => (p.1 : ℝ)).prod
      = R ^ c.length * Dets.Qe Cauer.chainPQ c σ := by
    rw [Matrix.det_smul, Fintype.card_fin, mul_assoc, h3]
  have e : ∑ j, ρY R c j * a j - ∑ j, ρY R c j * a j * x j
      = R * A * (Dets.hd c - ∑ j : Fin c.length,
          if (j : ℕ) = 0 then ((c.get j).2 : ℝ) * x j else 0) := by
    have := Dets.hd_sum c x 1
    rw [one_mul] at this
    rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have := (posS hc j).ne'
    rw [ha, ρY]
    split_ifs
    · field_simp
    · ring
  constructor
  · rw [g1, mul_assoc, d]
  · rw [g2, ← h2, ← d]
    have e' : ∑ j, ρY R c j * a j = ∑ j, ρY R c j * a j * x j
      + R * A * (Dets.hd c - ∑ j : Fin c.length,
          if (j : ℕ) = 0 then ((c.get j).2 : ℝ) * x j else 0) := by linarith
    rw [e']; ring

end
end BlowupThresholds.Model
