module

public import LinkedSwitching.Main
public import LinkedSwitching.Certificate
public import LinkedSwitching.Linked
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

@[expose] public section

/-! The statements for graphs. -/
namespace LinkedSwitching
open Matrix Polynomial Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem adj_ap (G : SimpleGraph V) (i j : V) : (G.Adj i j ∧ adj G i j = 1) ∨ (¬ G.Adj i j ∧ adj G i j = 0) := by
  classical
  have : adj G i j = if G.Adj i j then 1 else 0 := by simp only [adj, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [this, h]

theorem adj_01 (G : SimpleGraph V) (i j : V) : adj G i j = 0 ∨ adj G i j = 1 := by
  rcases adj_ap G i j with h | h
  · exact .inr h.2
  · exact .inl h.2

theorem adj_symm (G : SimpleGraph V) : (adj G)ᵀ = adj G := by
  ext i j
  rw [transpose_apply]
  rcases adj_ap G i j with h | h <;> rcases adj_ap G j i with h' | h' <;> rw [h.2, h'.2]
  · exact absurd h.1.symm h'.1
  · exact absurd h'.1.symm h.1

theorem adj_inj {G H : SimpleGraph V} (h : adj G = adj H) : G = H := by
  ext i j
  have := congrFun (congrFun h i) j
  rcases adj_ap G i j with h | h <;> rcases adj_ap H i j with h' | h' <;> rw [h.2, h'.2] at this
  · exact ⟨fun _ => h'.1, fun _ => h.1⟩
  · norm_num at this
  · norm_num at this
  · exact ⟨fun x => absurd x h.1, fun x => absurd x h'.1⟩

section
variable {ι : Type*} [Fintype ι]

theorem graph_iff (G : SimpleGraph V) {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ} (h : HasFactors (adj G) f E)
    (B : Matrix V V ℚ) : (∃ H : SimpleGraph V, B = adj H ∧ SameData (adj G) (adj H)) ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ SignedSum (adj G) E B := by
  constructor
  · rintro ⟨H, rfl, hs⟩
    exact ⟨adj_01 H, (criterion_iff (adj_symm G) (adj_symm H) h).1 hs⟩
  · rintro ⟨h01, hs⟩
    obtain ⟨D, hD, hb⟩ := signedSum_iff.1 hs
    have sB : ∀ i j, B i j = B j i := fun i j => by
      rw [(hb i j).2, (hb j i).2]
      refine sum_congr rfl fun k _ => ?_
      rw [(h.syms (adj_symm G) k i j).2]; ring
    have dB : ∀ i, B i i = 0 := fun i => by
      rw [(hb i i).2]
      have : ∀ k, D k i * D k i * (adj G * E k) i i = (adj G * E k) i i := fun k => by rw [sgn_sq (hD k i), one_mul]
      simp only [this]
      rw [(h.sums (adj_symm G) i i).2]
      rcases adj_ap G i i with x | x
      · exact absurd x.1 (G.loopless.irrefl i)
      · exact x.2
    let H : SimpleGraph V :=
      { Adj := fun i j => B i j = 1
        symm := ⟨fun i j e => (sB j i).trans e⟩
        loopless := ⟨fun i e => by rw [dB i] at e; norm_num at e⟩ }
    have hH : B = adj H := by
      ext i j
      rcases adj_ap H i j with x | x
      · rw [x.2]; exact x.1
      · rw [x.2]; exact (h01 i j).resolve_right x.1
    refine ⟨H, hH, ?_⟩
    rw [← hH]
    exact (criterion_iff (adj_symm G) (hH ▸ adj_symm H) h).2 hs
end

/-! ### Controllable graphs have distinct factors -/
theorem Controllable.cyclic {A : Matrix V V ℚ} (h : Controllable A) : Cyclic A := by
  unfold Cyclic
  have h1 := h.span_eq_top_of_card_eq_finrank' (by simp)
  rw [eq_top_iff, ← h1]
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨k, rfl⟩

theorem Controllable.squarefree {A : Matrix V V ℚ} (hA : Aᵀ = A) (h : Controllable A) : Squarefree A.charpoly := by
  intro q hq
  obtain ⟨r, hr⟩ := hq
  have h0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have q0 : q ≠ 0 := by rintro rfl; apply h0; rw [hr]; simp
  have r0 : r ≠ 0 := by rintro rfl; apply h0; rw [hr]; simp
  have hz : aeval A (q * r) * aeval A (q * r) = 0 := by
    rw [← map_mul, show q * r * (q * r) = A.charpoly * r by rw [hr]; ring, map_mul, aeval_self_charpoly, zero_mul]
  have hz' : aeval A (q * r) = 0 := by
    have hs := aeval_symm hA (q * r)
    ext i j
    have h1 := congrFun (congrFun hz j) j
    rw [Matrix.mul_apply] at h1
    have h2 : ∀ x, aeval A (q * r) j x = aeval A (q * r) x j := fun x => congrFun (congrFun hs x) j
    simp only [h2] at h1
    exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg _).1 h1 i (mem_univ i))
  have hc := h.cyclic.card_le (mul_ne_zero q0 r0) hz'
  have hd := charpoly_natDegree_eq_dim A
  rw [hr, natDegree_mul (mul_ne_zero q0 q0) r0, natDegree_mul q0 q0] at hd
  rw [natDegree_mul q0 r0] at hc
  exact isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree q0]; norm_cast; omega)

theorem exists_hasFactors {A : Matrix V V ℚ} (hA : Aᵀ = A) (h : Squarefree A.charpoly) :
    ∃ (m : ℕ) (f : Fin m → ℚ[X]) (E : Fin m → Matrix V V ℚ), HasFactors A f E := by
  classical
  have h0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  let T := (UniqueFactorizationMonoid.normalizedFactors A.charpoly).toFinset
  let e := T.equivFin
  let f : Fin T.card → ℚ[X] := fun k => (e.symm k : ℚ[X])
  have mem : ∀ k, f k ∈ UniqueFactorizationMonoid.normalizedFactors A.charpoly := fun k => Multiset.mem_toFinset.1 (e.symm k).2
  have hirr : ∀ k, Irreducible (f k) := fun k => UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (mem k)
  have hmon : ∀ k, (f k).Monic := fun k => by
    have h1 := UniqueFactorizationMonoid.normalize_normalized_factor _ (mem k)
    rw [← h1]; exact monic_normalize (hirr k).ne_zero
  have hinj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hprod : A.charpoly = ∏ k, f k := by
    have h1 : (∏ k, f k) = (UniqueFactorizationMonoid.normalizedFactors A.charpoly).prod := by
      have h2 : (∏ k, f k) = ∏ x ∈ T, x := by
        rw [← T.prod_coe_sort]
        exact e.symm.prod_comp fun x : T => (x : ℚ[X])
      rw [h2, Finset.prod, Multiset.map_id', Multiset.toFinset_val,
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors h0).1 h).dedup]
    have h3 := UniqueFactorizationMonoid.prod_normalizedFactors h0
    rw [← h1] at h3
    exact (eq_of_monic_of_associated (monic_prod_of_monic _ _ fun k _ => hmon k) A.charpoly_monic h3).symm
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨_, f, fun _ => 1, fun k => ⟨hmon k, hirr k⟩, hinj, hprod, fun k =>
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, fun x => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨a, ha⟩ := exists_poly_of (A := A) (fun k => ⟨hmon k, hirr k⟩) hinj hprod
  exact ⟨_, f, _, fun k => ⟨hmon k, hirr k⟩, hinj, hprod, fun k => isProj hA hprod ha k⟩
end LinkedSwitching
