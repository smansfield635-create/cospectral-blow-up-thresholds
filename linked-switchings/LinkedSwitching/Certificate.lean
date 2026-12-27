module

public import LinkedSwitching.Classes
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! A sufficient condition for reconstructibility, for any number of factors. -/
namespace LinkedSwitching
open Matrix Polynomial Finset

section linear
variable {K : Type*} [Field K]

/-- If the rows of `C` do not raise the rank, every solution of `M s = 0` solves `C s = 0`. -/
theorem solves_of_rank {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n] [DecidableEq n] (M : Matrix m n K) (C : Matrix m' n K)
    (h : (fromRows M C).rank = M.rank) {s : n → K} (hs : M *ᵥ s = 0) : C *ᵥ s = 0 := by
  have hk : LinearMap.ker (fromRows M C).mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    intro x hx
    have h1 : fromRows M C *ᵥ x = 0 := hx
    rw [fromRows_mulVec] at h1
    show M *ᵥ x = 0
    funext i; exact congrFun h1 (.inl i)
  have h1 := LinearMap.finrank_range_add_finrank_ker (fromRows M C).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have e : LinearMap.ker (fromRows M C).mulVecLin = LinearMap.ker M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hk ?_
    rw [Matrix.finrank_range_mulVecLin] at h1 h2
    omega
  have h3 : s ∈ LinearMap.ker (fromRows M C).mulVecLin := by rw [e]; exact hs
  have h4 : fromRows M C *ᵥ s = 0 := h3
  rw [fromRows_mulVec] at h4
  funext i; exact congrFun h4 (.inr i)
end linear

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set of edges that meets every cycle in an even number of edges is a cut. -/
theorem cut_of_cycles (E : ι → Matrix V V ℚ) (s : Unknown E → ZMod 2) (h : cycles E *ᵥ s = 0) :
    ∃ (a : V → ZMod 2) (b : ι → ZMod 2), ∀ x, s x = a x.1.1 + b x.1.2 := by
  classical
  let I : (Unknown E → ZMod 2) →ₗ[ZMod 2] ((V ⊕ ι) → ZMod 2) :=
    { toFun := fun c => Sum.elim (fun i => ∑ x, if x.1.1 = i then c x else 0) (fun k => ∑ x, if x.1.2 = k then c x else 0)
      map_add' := fun c c' => by
        funext y
        rcases y with i | k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, ← sum_add_distrib] <;>
          refine sum_congr rfl fun x _ => ?_ <;> split_ifs <;> simp
      map_smul' := fun r c => by
        funext y
        rcases y with i | k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply] <;>
          refine sum_congr rfl fun x _ => ?_ <;> split_ifs <;> simp }
  let φ : Module.Dual (ZMod 2) (Unknown E → ZMod 2) :=
    { toFun := fun c => ∑ x, c x * s x
      map_add' := fun c c' => by simp [add_mul, sum_add_distrib]
      map_smul' := fun r c => by simp [mul_sum, mul_assoc] }
  have hφ : φ ∈ (LinearMap.ker I).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro c hc
    have hc' : I c = 0 := hc
    have hcy : IsCycle E c := by
      constructor
      · intro i
        have : (∑ x, if x.1.1 = i then c x else 0) = 0 := congrFun hc' (.inl i)
        convert this
      · intro k
        have : (∑ x, if x.1.2 = k then c x else 0) = 0 := congrFun hc' (.inr k)
        convert this
    exact congrFun h ⟨c, hcy⟩
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun i => ψ (Pi.single (.inl i) 1), fun k => ψ (Pi.single (.inr k) 1), fun x => ?_⟩
  have h1 : φ (Pi.single x 1) = s x := by
    show ∑ y, (Pi.single x 1 : Unknown E → ZMod 2) y * s y = s x
    simp [Pi.single_apply]
  have h2 : I (Pi.single x 1) = Pi.single (.inl x.1.1) 1 + Pi.single (.inr x.1.2) 1 := by
    funext y
    rcases y with i | k
    · show (∑ y, if y.1.1 = i then (Pi.single x 1 : Unknown E → ZMod 2) y else 0) = _
      rw [sum_eq_single x (fun y _ hy => by simp [Pi.single_apply, hy]) (by simp)]
      simp [Pi.single_apply, eq_comm]
    · show (∑ y, if y.1.2 = k then (Pi.single x 1 : Unknown E → ZMod 2) y else 0) = _
      rw [sum_eq_single x (fun y _ hy => by simp [Pi.single_apply, hy]) (by simp)]
      simp [Pi.single_apply, eq_comm]
  rw [← h1, ← hψ, ← map_add, ← h2]; rfl

theorem proj_row {A E : Matrix V V ℚ} {f : ℚ[X]} (h : IsSpectralProjection A f E) {i : V} (h0 : E i i = 0) (j : V) :
    E i j = 0 := by
  have h1 := congrFun (congrFun h.2.1 i) i
  rw [Matrix.mul_apply, h0] at h1
  have h2 : ∀ x, E x i = E i x := fun x => congrFun (congrFun h.1 i) x
  simp only [h2] at h1
  exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg _).1 h1 j (mem_univ j))

/-- **The rank condition.** -/
theorem eq_of_rank {A B : Matrix V V ℚ} {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : HasFactors A f E) (A0 : ∀ i j, A i j = 0 ∨ A i j = 1) (B0 : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hr : (fromRows (equations A E) (cycles E)).rank = (equations A E).rank) (hs : SameData A B) : B = A := by
  classical
  obtain ⟨D, hD, hs⟩ := signedSum_iff.1 ((criterion_iff hA hB h).1 hs)
  have z1 : ∀ k i j, E k i i = 0 → E k i j = 0 ∧ (A * E k) i j = 0 := by
    intro k i j e
    refine ⟨proj_row (h.2.2.2 k) e j, ?_⟩
    rw [(h.syms hA k i j).2, Matrix.mul_apply]
    refine sum_eq_zero fun x _ => ?_
    rw [(h.syms hA k x i).1, proj_row (h.2.2.2 k) e x, mul_zero]
  have z2 : ∀ k i j, E k j j = 0 → E k i j = 0 ∧ (A * E k) i j = 0 := by
    intro k i j e
    rw [(h.syms hA k i j).1, (h.syms hA k i j).2]
    exact z1 k j i e
  have red : ∀ (p : ι → ℚ) i j, ∑ k ∈ common E i j, p k * E k i j = ∑ k, p k * E k i j ∧
      ∑ k ∈ common E i j, p k * (A * E k) i j = ∑ k, p k * (A * E k) i j := by
    intro p i j
    have : ∀ k, k ∉ common E i j → E k i j = 0 ∧ (A * E k) i j = 0 := by
      intro k hk
      simp only [common, mem_filter, mem_univ, true_and, not_and_or, not_not] at hk
      rcases hk with e | e
      · exact z1 k i j e
      · exact z2 k i j e
    constructor
    · exact sum_subset (subset_univ _) fun k _ hk => by rw [(this k hk).1, mul_zero]
    · exact sum_subset (subset_univ _) fun k _ hk => by rw [(this k hk).2, mul_zero]
  -- the signs satisfy the conditions
  have al : ∀ i j, i ≠ j → Allowed A E i j fun k => D k i * D k j := by
    intro i j hij
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rcases hD k i with e | e <;> rcases hD k j with e' | e' <;> simp [e, e']
    · rw [(red _ i j).1, ← (hs i j).1, Matrix.one_apply_ne hij]
    · rw [(red _ i j).2, ← (hs i j).2]; exact B0 i j
  let σ : ℚ → ZMod 2 := fun x => if x = 1 then 0 else 1
  have σm : ∀ x y : ℚ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → σ x + σ y = σ (x * y) := by
    have e : (-1 : ℚ) ≠ 1 := by norm_num
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [σ, e]
    decide
  let s : Unknown E → ZMod 2 := fun x => σ (D x.1.2 x.1.1)
  have ev : ∀ (i : V) (k : ι), E k i i ≠ 0 → ∑ x : Unknown E, (if x.1 = (i, k) then (1 : ZMod 2) else 0) * s x = σ (D k i) := by
    intro i k hk
    rw [sum_eq_single ⟨(i, k), hk⟩]
    · simp [s]
    · intro x _ hx
      have : x.1 ≠ (i, k) := fun e => hx (Subtype.ext e)
      simp [this]
    · simp
  have hM : equations A E *ᵥ s = 0 := by
    funext y
    rcases y with ⟨i, j, k, l⟩ | ⟨i, j, k⟩
    · show ∑ x, equations A E (.inl (i, j, k, l)) x * s x = 0
      simp only [equations]
      split_ifs with hc
      · obtain ⟨hR, hk, hl⟩ := hc
        have hk' := (mem_filter.1 hk).2
        have hl' := (mem_filter.1 hl).2
        simp only [add_mul, sum_add_distrib]
        rw [ev i k hk'.1, ev j k hk'.2, ev i l hl'.1, ev j l hl'.2, σm _ _ (hD k i) (hD k j), add_assoc,
          σm _ _ (hD l i) (hD l j), hR.2.2 _ (al i j hR.1) k hk l hl]
        exact CharTwo.add_self_eq_zero _
      · simp
    · show ∑ x, equations A E (.inr (i, j, k)) x * s x = 0
      simp only [equations]
      split_ifs with hc
      · obtain ⟨hR, hk, hn⟩ := hc
        have hk' := (mem_filter.1 hk).2
        simp only [add_mul, sum_add_distrib]
        rw [ev i k hk'.1, ev j k hk'.2, σm _ _ (hD k i) (hD k j)]
        have h1 := al i j hR.1
        rcases h1.1 k with e | e
        · dsimp only at e; rw [e]; simp [σ]
        · exfalso
          apply hn
          have c : ∀ l ∈ common E i j, D l i * D l j = -1 := fun l hl => (hR.2.2 _ h1 l hl k hk).trans e
          refine ⟨fun _ => .inr rfl, ?_, ?_⟩
          · rw [← h1.2.1]; exact sum_congr rfl fun l hl => congrArg (· * E l i j) (c l hl).symm
          · have e' : ∑ l ∈ common E i j, (-1 : ℚ) * (A * E l) i j = ∑ l ∈ common E i j, D l i * D l j * (A * E l) i j :=
              sum_congr rfl fun l hl => by rw [c l hl]
            rw [e']; exact h1.2.2
      · simp
  obtain ⟨a, b, hab⟩ := cut_of_cycles E s (solves_of_rank _ _ hr hM)
  let τ : ZMod 2 → ℚ := fun x => if x = 0 then 1 else -1
  have τm : ∀ x y, τ (x + y) = τ x * τ y := by
    have e : (1 : ZMod 2) ≠ 0 := by decide
    have e' : (1 : ZMod 2) + 1 = 0 := by decide
    intro x y
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    have hy : y = 0 ∨ y = 1 := by revert y; decide
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [τ, e, e']
  have τs : ∀ x, τ x * τ x = 1 := by intro x; dsimp only [τ]; split_ifs <;> norm_num
  have τσ : ∀ x, (x = 1 ∨ x = -1) → τ (σ x) = x := by
    have e : (-1 : ℚ) ≠ 1 := by norm_num
    rintro x (rfl | rfl) <;> simp [σ, τ, e]
  have hDf : ∀ k i, E k i i ≠ 0 → D k i = τ (a i) * τ (b k) := by
    intro k i hk
    rw [← τm, ← hab ⟨(i, k), hk⟩, τσ _ (hD k i)]
  ext i j
  have hB' : B i j = τ (a i) * τ (a j) * A i j := by
    rw [(hs i j).2, ← (h.sums hA i j).2, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases e1 : E k i i = 0
    · rw [(z1 k i j e1).2, mul_zero, mul_zero]
    by_cases e2 : E k j j = 0
    · rw [(z2 k i j e2).2, mul_zero, mul_zero]
    rw [hDf k i e1, hDf k j e2]
    linear_combination τ (a i) * τ (a j) * (A * E k) i j * τs (b k)
  have t1 : ∀ x, τ x = 1 ∨ τ x = -1 := by intro x; dsimp only [τ]; split_ifs <;> simp
  rcases A0 i j with e | e
  · rw [hB', e, mul_zero]
  · rw [e] at hB' ⊢
    rcases B0 i j with e' | e'
    · exfalso
      rw [e'] at hB'
      rcases t1 (a i) with x | x <;> rcases t1 (a j) with y | y <;> rw [x, y] at hB' <;> norm_num at hB'
    · exact e'
end LinkedSwitching
