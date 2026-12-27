module

public import LinkedSwitching.Criterion

@[expose] public section

/-! Two and three factors. -/
namespace LinkedSwitching
open Matrix Polynomial Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable {ι : Type*} [Fintype ι] {A B : Matrix V V ℚ} {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ}

theorem HasFactors.sums (hA : Aᵀ = A) (h : HasFactors A f E) (i j : V) :
    ∑ k, E k i j = (1 : Matrix V V ℚ) i j ∧ ∑ k, (A * E k) i j = A i j := by
  classical
  obtain ⟨h1, -, -⟩ := h.facts hA
  constructor
  · rw [← h1, Matrix.sum_apply]
  · conv_rhs => rw [← mul_one A, ← h1, mul_sum, Matrix.sum_apply]

theorem HasFactors.syms (hA : Aᵀ = A) (h : HasFactors A f E) (k : ι) (i j : V) :
    E k i j = E k j i ∧ (A * E k) i j = (A * E k) j i := by
  classical
  obtain ⟨-, -, h3⟩ := h.facts hA
  have e : (E k)ᵀ = E k := (h.2.2.2 k).1
  constructor
  · conv_lhs => rw [← e]
    rfl
  · have : (A * E k)ᵀ = A * E k := by rw [transpose_mul, hA, e, (h3 k).eq]
    conv_lhs => rw [← this]
    rfl

theorem signedSum_iff : SignedSum A E B ↔ ∃ D : ι → V → ℚ, (∀ k i, D k i = 1 ∨ D k i = -1) ∧
    ∀ i j, (1 : Matrix V V ℚ) i j = ∑ k, D k i * D k j * E k i j ∧ B i j = ∑ k, D k i * D k j * (A * E k) i j := by
  constructor
  · rintro ⟨D, hD, h1, h2⟩
    exact ⟨D, hD, fun i j => ⟨by rw [← signed_apply, ← h1], by rw [← signed_apply, ← h2]⟩⟩
  · rintro ⟨D, hD, h⟩
    exact ⟨D, hD, by ext i j; rw [signed_apply]; exact (h i j).1, by ext i j; rw [signed_apply]; exact (h i j).2⟩

theorem sgn_sq {x : ℚ} (h : x = 1 ∨ x = -1) : x * x = 1 := by rcases h with h | h <;> simp [h]

/-- A single switching has the same data. -/
theorem single_sameData (hA : Aᵀ = A) (hB : Bᵀ = B) (h : HasFactors A f E) (k₀ : ι) (hs : SingleSwitching A (f k₀) B) :
    SameData A B := by
  classical
  obtain ⟨E', W, d, hE, hd, hin, hout⟩ := hs
  obtain rfl := hE.unique (h.2.2.2 k₀)
  rw [criterion_iff hA hB h, signedSum_iff]
  refine ⟨fun k i => d i * if k = k₀ ∧ W i then -1 else 1, fun k i => ?_, fun i j => ?_⟩
  · rcases hd i with e | e <;> dsimp only <;> split_ifs <;> simp [e]
  have key : ∀ M : ι → ℚ, ∑ k, (d i * if k = k₀ ∧ W i then -1 else 1) * (d j * if k = k₀ ∧ W j then -1 else 1) * M k
      = d i * d j * (∑ k, M k - if (W i ↔ W j) then 0 else 2 * M k₀) := by
    intro M
    have e : (if (W i ↔ W j) then 0 else 2 * M k₀) = ∑ k, if k = k₀ then (if (W i ↔ W j) then 0 else 2 * M k) else 0 := by
      simp
    rw [e, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = k₀ <;> by_cases h1 : W i <;> by_cases h2 : W j <;> simp [hk, h1, h2] <;> ring
  obtain ⟨s1, s2⟩ := h.sums hA i j
  have di := sgn_sq (hd i)
  have dj := sgn_sq (hd j)
  rw [key fun k => E k i j, key fun k => (A * E k) i j, s1, s2]
  by_cases hw : W i ↔ W j
  · have b := hin i j hw
    simp only [hw, ite_true, sub_zero]
    constructor
    · by_cases e : i = j
      · subst e; rw [di, one_mul]
      · simp [e]
    · rw [← b]; linear_combination (-(B i j) * (d j * d j)) * di - B i j * dj
  · obtain ⟨b0, b⟩ := hout i j hw
    have e : i ≠ j := by rintro rfl; exact hw Iff.rfl
    simp only [hw, ite_false, b0, Matrix.one_apply, e]
    refine ⟨by simp, ?_⟩
    have b' : d i * d j * B i j = A i j - 2 * (A * E k₀) i j := by rw [b]; simp [Matrix.sub_apply, two_mul, two_smul]
    rw [← b']; linear_combination (-(B i j) * (d j * d j)) * di - B i j * dj
end

/-- Two factors: every graph with the same data is a single switching (Wang and Xu). -/
theorem two_iff {A B : Matrix V V ℚ} {f : Fin 2 → ℚ[X]} {E : Fin 2 → Matrix V V ℚ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : HasFactors A f E) : SameData A B ↔ SingleSwitching A (f 0) B := by
  refine ⟨fun hs => ?_, single_sameData hA hB h 0⟩
  obtain ⟨D, hD, hs⟩ := signedSum_iff.1 ((criterion_iff hA hB h).1 hs)
  refine ⟨E 0, fun i => D 0 i = D 1 i, D 1, h.2.2.2 0, hD 1, fun i j hw => ?_, fun i j hw => ?_⟩
  all_goals
    obtain ⟨h1, h2⟩ := hs i j
    obtain ⟨s1, s2⟩ := h.sums hA i j
    rw [Fin.sum_univ_two] at h1 h2 s1 s2
    have a := sgn_sq (hD 1 i)
    have b := sgn_sq (hD 1 j)
  · have c : D 0 i * D 0 j = D 1 i * D 1 j := by
      rcases hD 0 i with e0 | e0 <;> rcases hD 1 i with e1 | e1 <;> rcases hD 0 j with e2 | e2 <;>
        rcases hD 1 j with e3 | e3 <;> simp only [e0, e1, e2, e3] at hw ⊢ <;> revert hw <;> norm_num
    rw [c] at h2
    rw [h2, ← s2]
    linear_combination ((A * E 0) i j + (A * E 1) i j) * (D 1 j * D 1 j) * a + ((A * E 0) i j + (A * E 1) i j) * b
  · have c : D 0 i * D 0 j = -(D 1 i * D 1 j) := by
      rcases hD 0 i with e0 | e0 <;> rcases hD 1 i with e1 | e1 <;> rcases hD 0 j with e2 | e2 <;>
        rcases hD 1 j with e3 | e3 <;> simp only [e0, e1, e2, e3] at hw ⊢ <;> revert hw <;> norm_num
    have e : i ≠ j := by rintro rfl; exact hw Iff.rfl
    rw [c] at h1 h2
    simp only [Matrix.one_apply, e, ite_false] at h1 s1
    have cc : D 1 i * D 1 j * (D 1 i * D 1 j) = 1 := by linear_combination (D 1 j * D 1 j) * a + b
    refine ⟨?_, ?_⟩
    · have : E 1 i j - E 0 i j = 0 := by linear_combination (-(E 1 i j - E 0 i j)) * cc - (D 1 i * D 1 j) * h1
      linarith
    · have t : (A - 2 • (A * E 0)) i j = A i j - 2 * (A * E 0) i j := by simp [Matrix.sub_apply, two_mul, two_smul]
      rw [t, h2, ← s2]
      linear_combination ((A * E 1) i j - (A * E 0) i j) * cc

/-! ### Three factors -/
theorem encode (s : Fin 3 → ℚ) (h : ∀ k, s k = 1 ∨ s k = -1) :
    ∃ (w : Option (Fin 3)) (d : ℚ), (d = 1 ∨ d = -1) ∧ ∀ k, s k = d * if w = some k then -1 else 1 := by
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2
  · exact ⟨none, 1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨some 2, 1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨some 1, 1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨some 0, -1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨some 0, 1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨some 1, -1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨some 2, -1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨none, -1, by simp, by intro k; fin_cases k <;> simp [h0, h1, h2]⟩

theorem third : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

theorem flip_sum (k : Fin 3) (x : Fin 3 → ℚ) : (if (0 : Fin 3) = k then (-1 : ℚ) else 1) * x 0
    + (if (1 : Fin 3) = k then (-1 : ℚ) else 1) * x 1 + (if (2 : Fin 3) = k then (-1 : ℚ) else 1) * x 2
    = x 0 + x 1 + x 2 - 2 * x k := by
  fin_cases k <;> simp <;> ring

theorem three_iff {A B : Matrix V V ℚ} {f : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : HasFactors A f E) : SameData A B ↔ ∃ W d, FourClasses A E B W d := by
  have tt : ∀ k i j, (A - 2 • (A * E k)) i j = A i j - 2 * (A * E k) i j := fun k i j => by
    simp [Matrix.sub_apply, two_mul, two_smul]
  rw [criterion_iff hA hB h, signedSum_iff]
  constructor
  · rintro ⟨D, hD, hs⟩
    choose W d hd hW using fun i => encode (fun k => D k i) fun k => hD k i
    refine ⟨W, d, hd, fun u v e => ?_, fun u v k e e' => ?_, fun u v i j k hij hi hj e e' => ?_⟩
    all_goals
      obtain ⟨h1, h2⟩ := hs u v
      obtain ⟨s1, s2⟩ := h.sums hA u v
      simp only [hW, Fin.sum_univ_three] at h1 h2 s1 s2
      have cc : d u * d v * (d u * d v) = 1 := by
        linear_combination (d v * d v) * sgn_sq (hd u) + sgn_sq (hd v)
    · rw [e] at h2
      have q : ∀ k : Fin 3, (if W v = some k then (-1 : ℚ) else 1) * (if W v = some k then -1 else 1) = 1 := by
        intro k; split_ifs <;> norm_num
      rw [h2, ← s2]
      linear_combination ((A * E 0) u v + (A * E 1) u v + (A * E 2) u v) * cc
        + d u * d v * (d u * d v) * ((A * E 0) u v * q 0 + (A * E 1) u v * q 1 + (A * E 2) u v * q 2)
    · have ne : u ≠ v := by rintro rfl; rw [e] at e'; cases e'
      simp only [Matrix.one_apply, ne, ite_false] at h1 s1
      rw [tt]
      fin_cases k <;> simp [e, e'] at h1 h2 ⊢ <;> refine ⟨?_, ?_⟩
      all_goals first
        | (rw [h2, ← s2]; linear_combination (-(A * E 0) u v + (A * E 1) u v + (A * E 2) u v) * cc)
        | (rw [h2, ← s2]; linear_combination ((A * E 0) u v - (A * E 1) u v + (A * E 2) u v) * cc)
        | (rw [h2, ← s2]; linear_combination ((A * E 0) u v + (A * E 1) u v - (A * E 2) u v) * cc)
        | linear_combination (1/2) * s1 + (1/2) * (d u * d v) * h1 + (1/2) * (-(E 0) u v + (E 1) u v + (E 2) u v) * cc
        | linear_combination (1/2) * s1 + (1/2) * (d u * d v) * h1 + (1/2) * ((E 0) u v - (E 1) u v + (E 2) u v) * cc
        | linear_combination (1/2) * s1 + (1/2) * (d u * d v) * h1 + (1/2) * ((E 0) u v + (E 1) u v - (E 2) u v) * cc
    · have ne : u ≠ v := by rintro rfl; rw [e] at e'; exact hij (Option.some.inj e')
      simp only [Matrix.one_apply, ne, ite_false] at h1 s1
      rw [tt]
      fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hi hj <;>
        simp [e, e'] at h1 h2 ⊢ <;> refine ⟨?_, ?_⟩
      all_goals first
        | (rw [h2, ← s2]; linear_combination ((A * E 0) u v - (A * E 1) u v - (A * E 2) u v) * cc)
        | (rw [h2, ← s2]; linear_combination (-(A * E 0) u v + (A * E 1) u v - (A * E 2) u v) * cc)
        | (rw [h2, ← s2]; linear_combination (-(A * E 0) u v - (A * E 1) u v + (A * E 2) u v) * cc)
        | linear_combination (1/2) * s1 - (1/2) * (d u * d v) * h1 - (1/2) * ((E 0) u v - (E 1) u v - (E 2) u v) * cc
        | linear_combination (1/2) * s1 - (1/2) * (d u * d v) * h1 - (1/2) * (-(E 0) u v + (E 1) u v - (E 2) u v) * cc
        | linear_combination (1/2) * s1 - (1/2) * (d u * d v) * h1 - (1/2) * (-(E 0) u v - (E 1) u v + (E 2) u v) * cc
  · rintro ⟨W, d, hd, c1, c2, c3⟩
    have sB : ∀ u v, B u v = B v u := fun u v => congrFun (congrFun hB v) u
    have sA : ∀ u v, A u v = A v u := fun u v => congrFun (congrFun hA v) u
    simp only [tt] at c2 c3
    have c2' : ∀ u v k, W u = some k → W v = none → E k u v = 0 ∧ d u * d v * B u v = A u v - 2 * (A * E k) u v := by
      intro u v k e e'
      obtain ⟨a, b⟩ := c2 v u k e' e
      rw [(h.syms hA k u v).1, (h.syms hA k u v).2, sB u v, sA u v, mul_comm (d u)]
      exact ⟨a, b⟩
    refine ⟨fun k i => d i * if W i = some k then -1 else 1, fun k i => ?_, fun u v => ?_⟩
    · rcases hd i with e | e <;> dsimp only <;> split_ifs <;> simp [e]
    obtain ⟨s1, s2⟩ := h.sums hA u v
    simp only [Fin.sum_univ_three] at s1 s2 ⊢
    have cc : d u * d v * (d u * d v) = 1 := by
      linear_combination (d v * d v) * sgn_sq (hd u) + sgn_sq (hd v)
    have one : (1 : Matrix V V ℚ) u v = d u * d v * (1 : Matrix V V ℚ) u v := by
      by_cases e : u = v
      · subst e; rw [sgn_sq (hd u), one_mul]
      · simp [e]
    by_cases e : W u = W v
    · have q : ∀ k : Fin 3, (if W v = some k then (-1 : ℚ) else 1) * (if W v = some k then -1 else 1) = 1 := by
        intro k; split_ifs <;> norm_num
      have b := c1 u v e
      rw [e]
      constructor
      · rw [one, ← s1]
        linear_combination (-(d u * d v)) * ((E 0) u v * q 0 + (E 1) u v * q 1 + (E 2) u v * q 2)
      · linear_combination (-(B u v)) * cc + d u * d v * b - d u * d v * s2
          - d u * d v * ((A * E 0) u v * q 0 + (A * E 1) u v * q 1 + (A * E 2) u v * q 2)
    · have ne : u ≠ v := fun e' => e (by rw [e'])
      simp only [Matrix.one_apply, ne, ite_false] at s1 ⊢
      have key : ∃ (k : Fin 3) (r : ℚ), E k u v = 0 ∧ d u * d v * B u v = r * (A u v - 2 * (A * E k) u v) ∧
          ∀ l : Fin 3, (if W u = some l then (-1 : ℚ) else 1) * (if W v = some l then -1 else 1) = r * if l = k then -1 else 1 := by
        rcases hu : W u with _ | i <;> rcases hv : W v with _ | j
        · rw [hu, hv] at e; exact absurd rfl e
        · obtain ⟨a, b⟩ := c2 u v j hu hv
          exact ⟨j, 1, a, by rw [b, one_mul], fun l => by simp [eq_comm]⟩
        · obtain ⟨a, b⟩ := c2' u v i hu hv
          exact ⟨i, 1, a, by rw [b, one_mul], fun l => by simp [eq_comm]⟩
        · have hij : i ≠ j := by rintro rfl; exact e (by rw [hu, hv])
          obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := third i j
          obtain ⟨a, b⟩ := c3 u v i j k hij hk1 hk2 hu hv
          refine ⟨k, -1, a, by rw [b]; ring, fun l => ?_⟩
          simp only [Option.some.injEq]
          clear hu hv a b e
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp at hij hk1 hk2 ⊢
      obtain ⟨k, r, a, b, c⟩ := key
      have c' : ∀ (l : Fin 3) (x : ℚ), d u * (if W u = some l then -1 else 1) * (d v * if W v = some l then -1 else 1) * x
          = d u * d v * r * ((if l = k then -1 else 1) * x) := fun l x => by
        linear_combination d u * d v * x * c l
      simp only [c']
      have t1 := flip_sum k fun l => E l u v
      have t2 := flip_sum k fun l => (A * E l) u v
      constructor
      · linear_combination (-(d u * d v * r)) * t1 - d u * d v * r * s1 + 2 * (d u * d v * r) * a
      · have : B u v = d u * d v * (r * (A u v - 2 * (A * E k) u v)) := by
          linear_combination (-(B u v)) * cc + d u * d v * b
        rw [this, ← s2]
        linear_combination (-(d u * d v * r)) * t2

/-- With at most two classes it is a single switching. -/
theorem single_of_two_classes {A B : Matrix V V ℚ} {f : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ} (hA : Aᵀ = A)
    (hB : Bᵀ = B) (h : HasFactors A f E) {W : V → Option (Fin 3)} {d : V → ℚ} (hW : FourClasses A E B W d)
    (a b : Option (Fin 3)) (hab : ∀ u, W u = a ∨ W u = b) : ∃ k, SingleSwitching A (f k) B := by
  obtain ⟨hd, c1, c2, c3⟩ := hW
  have sB : ∀ u v, B u v = B v u := fun u v => congrFun (congrFun hB v) u
  have sA : ∀ u v, A u v = A v u := fun u v => congrFun (congrFun hA v) u
  have tt : ∀ k i j, (A - 2 • (A * E k)) i j = A i j - 2 * (A * E k) i j := fun k i j => by
    simp [Matrix.sub_apply, two_mul, two_smul]
  have sT : ∀ k i j, (A - 2 • (A * E k)) i j = (A - 2 • (A * E k)) j i := fun k i j => by
    rw [tt, tt, sA i j, (h.syms hA k i j).2]
  -- the classes `none` and `some k`
  have A1 : ∀ k, (∀ u, W u = none ∨ W u = some k) → SingleSwitching A (f k) B := by
    intro k hk
    refine ⟨E k, fun u => W u = none, d, h.2.2.2 k, hd, fun u v e => c1 u v ?_, fun u v e => ?_⟩
    · rcases hk u with hu | hu <;> rcases hk v with hv | hv <;> simp_all
    · rcases hk u with hu | hu <;> rcases hk v with hv | hv
      · exact absurd (by simp [hu, hv]) e
      · exact c2 u v k hu hv
      · obtain ⟨x, y⟩ := c2 v u k hv hu
        rw [(h.syms hA k u v).1, sB u v, sT, mul_comm (d u)]; exact ⟨x, y⟩
      · exact absurd (by simp [hu, hv]) e
  -- the classes `some i` and `some j`
  have A2 : ∀ i j, i ≠ j → (∀ u, W u = some i ∨ W u = some j) → ∃ k, SingleSwitching A (f k) B := by
    intro i j hij hk
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := third i j
    have hij' : some i ≠ some j := fun e => hij (Option.some.inj e)
    refine ⟨k, E k, fun u => W u = some i, fun u => if W u = some i then d u else -d u, h.2.2.2 k, fun u => ?_,
      fun u v e => ?_, fun u v e => ?_⟩
    · dsimp only; split_ifs
      · exact hd u
      · rcases hd u with e | e <;> simp [e]
    · have := c1 u v (by rcases hk u with hu | hu <;> rcases hk v with hv | hv <;> simp_all)
      dsimp only at e ⊢
      rw [← this]
      by_cases x : W v = some i
      · rw [ite_eq_left (e.2 x), ite_eq_left x]
      · rw [ite_eq_right fun y => x (e.1 y), ite_eq_right x]; ring
    · dsimp only
      rcases hk u with hu | hu <;> rcases hk v with hv | hv
      · exact absurd (by simp [hu, hv]) e
      · obtain ⟨x, y⟩ := c3 u v i j k hij hk1 hk2 hu hv
        rw [ite_eq_left hu, ite_eq_right (by rw [hv]; exact hij'.symm)]
        exact ⟨x, by linear_combination -y⟩
      · obtain ⟨x, y⟩ := c3 v u i j k hij hk1 hk2 hv hu
        rw [ite_eq_left hv, ite_eq_right (by rw [hu]; exact hij'.symm), (h.syms hA k u v).1, sB u v, sT]
        exact ⟨x, by linear_combination -y⟩
      · exact absurd (by simp [hu, hv, hij'.symm]) e
  rcases a with _ | i <;> rcases b with _ | j
  · exact ⟨0, A1 0 fun u => .inl (by simpa using hab u)⟩
  · exact ⟨j, A1 j hab⟩
  · exact ⟨i, A1 i fun u => (hab u).symm⟩
  · by_cases hij : i = j
    · subst hij; exact ⟨i, A1 i fun u => .inr (by simpa using hab u)⟩
    · exact A2 i j hij hab
end LinkedSwitching
