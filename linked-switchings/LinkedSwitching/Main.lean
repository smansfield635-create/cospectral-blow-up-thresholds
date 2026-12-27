module

public import LinkedSwitching.SeedPoly
public import LinkedSwitching.SeedSplit
public import LinkedSwitching.Sets

@[expose] public section

/-! # The infinite family -/

namespace LinkedSwitching

open Matrix Polynomial

set_option linter.unusedSectionVars false

/-- Entries `0` and `1`, with zero diagonal. -/
def ZeroOne {V : Type*} (A : Matrix V V ℚ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 0

theorem ZeroOne.corona {V : Type*} [DecidableEq V] {A : Matrix V V ℚ} (h : ZeroOne A) :
    ZeroOne (corona A) := by
  constructor
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact h.1 i j
    · change (1 : Matrix V V ℚ) i j = 0 ∨ (1 : Matrix V V ℚ) i j = 1
      rw [Matrix.one_apply]; split_ifs <;> simp
    · change (1 : Matrix V V ℚ) i j = 0 ∨ (1 : Matrix V V ℚ) i j = 1
      rw [Matrix.one_apply]; split_ifs <;> simp
    · exact Or.inl rfl
  · intro i
    rcases i with i | i
    · exact h.2 i
    · rfl

theorem qmat_zeroOne {L : List (List ℤ)} (h : ∀ i j : Fin 41, (ent L i j = 0 ∨ ent L i j = 1) ∧
    ent L i i = 0) : ZeroOne (qmat L) := by
  constructor
  · intro i j
    rcases (h i j).1 with e | e
    · left; rw [qmat_apply, e]; simp
    · right; rw [qmat_apply, e]; simp
  · intro i; rw [qmat_apply, (h i i).2]; simp

/-- The graph with a given symmetric `0`-`1` adjacency matrix. -/
def toGraph {V : Type*} (A : Matrix V V ℚ) (hs : Aᵀ = A) (h : ZeroOne A) : SimpleGraph V where
  Adj i j := A i j = 1
  symm := ⟨fun i j hij => by rw [← hs, transpose_apply]; exact hij⟩
  loopless := ⟨fun i hi => by rw [h.2 i] at hi; exact zero_ne_one hi⟩

section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem adj_apply (G : SimpleGraph V) (i j : V) [Decidable (G.Adj i j)] :
    adj G i j = if G.Adj i j then 1 else 0 := by
  classical
  unfold adj
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

theorem adj_toGraph {A : Matrix V V ℚ} (hs : Aᵀ = A) (h : ZeroOne A) : adj (toGraph A hs h) = A := by
  classical
  ext i j
  rw [adj_apply]
  have hd : (toGraph A hs h).Adj i j ↔ A i j = 1 := Iff.rfl
  rcases h.1 i j with e | e <;> simp [hd, e]

theorem adj_injective {G H : SimpleGraph V} (h : adj G = adj H) : G = H := by
  classical
  ext i j
  have e := congrFun (congrFun h i) j
  rw [adj_apply, adj_apply] at e
  by_cases a : G.Adj i j <;> by_cases b : H.Adj i j <;> simp_all

theorem adj_zeroOne (G : SimpleGraph V) (i j : V) : adj G i j = 0 ∨ adj G i j = 1 := by
  classical
  rw [adj_apply]; split_ifs <;> simp

end

/-- The invariant at every stage. -/
theorem stage (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A R : Matrix V V ℚ)
    (E : Fin 3 → Matrix V V ℚ) (D : Fin 3 → V → ℚ), Fintype.card V = 41 * 2 ^ k ∧
      Split A R (fun j => (twist^[k]) ((sF j).map (Int.castRingHom ℚ))) E D ∧
      ZeroOne A ∧ ZeroOne (Rᵀ * A * R) := by
  induction k with
  | zero =>
    refine ⟨Fin 41, inferInstance, inferInstance, sA, sR, sE, sD, by simp, seed_split,
      qmat_zeroOne A_entries, ?_⟩
    rw [sA_conj]
    exact qmat_zeroOne B_entries
  | succ k ih =>
    obtain ⟨V, _, _, A, R, E, D, hc, hs, hA, hB⟩ := ih
    refine ⟨V ⊕ V, inferInstance, inferInstance, corona A, dbl R,
      fun j => dbl (E j), fun j => Sum.elim (D j) (D j), ?_, ?_, hA.corona, ?_⟩
    · rw [Fintype.card_sum, hc]; ring
    · simp only [Function.iterate_succ_apply']
      exact hs.corona
    · rw [corona_conj hs.R_orth]
      exact hB.corona

theorem sF_irreducible (j : Fin 3) (k : ℕ) :
    Irreducible ((twist^[k]) ((sF j).map (Int.castRingHom ℚ))) := by
  fin_cases j
  · exact irr1 k
  · exact irr2 k
  · exact irr3 k

theorem natDegree_twist_iterate {f : ℚ[X]} (hf : f.Monic) (k : ℕ) :
    ((twist^[k]) f).Monic ∧ ((twist^[k]) f).natDegree = f.natDegree * 2 ^ k := by
  induction k with
  | zero => exact ⟨hf, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(twist_monic_natDegree ih.1).1, ?_⟩
    rw [(twist_monic_natDegree ih.1).2, ih.2]; ring

theorem sF_natDegree (j : Fin 3) (k : ℕ) :
    ((twist^[k]) ((sF j).map (Int.castRingHom ℚ))).natDegree + 2 ^ k = (fT j).length * 2 ^ k := by
  rw [(natDegree_twist_iterate ((sF_monic j).map _) k).2, (sF_monic j).natDegree_map,
    ← (toPoly_monic _ (last_ok j)).2, sF]
  ring

theorem fT_length : (fT 0).length = 4 ∧ (fT 1).length = 4 ∧ (fT 2).length = 36 := by
  decide +kernel

/-- **Main theorem.** For every `k` there are two graphs on `41 * 2 ^ k` vertices, both
controllable, with the same characteristic polynomial and the same characteristic polynomials after
deleting any vertex, that are not isomorphic. The characteristic polynomial is a product of three
distinct irreducible factors, of degrees `3 * 2 ^ k`, `3 * 2 ^ k` and `35 * 2 ^ k`, and no single
switching, for any set of factors, changes the first graph. -/
theorem exists_linked_pair_proof (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : SimpleGraph V),
      Fintype.card V = 41 * 2 ^ k ∧
      Controllable (adj G) ∧ Controllable (adj H) ∧
      SameData (adj G) (adj H) ∧
      IsEmpty (G ≃g H) ∧
      (∃ f₁ f₂ f₃ : ℚ[X], Irreducible f₁ ∧ Irreducible f₂ ∧ Irreducible f₃ ∧
        f₁.Monic ∧ f₂.Monic ∧ f₃.Monic ∧ f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧
        f₁.natDegree = 3 * 2 ^ k ∧ f₂.natDegree = 3 * 2 ^ k ∧ f₃.natDegree = 35 * 2 ^ k ∧
        (adj G).charpoly = f₁ * f₂ * f₃) ∧
      ∀ (f : ℚ[X]) (K : SimpleGraph V), f.Monic → f ∣ (adj G).charpoly →
        SingleSwitching (adj G) f (adj K) → K = G := by
  obtain ⟨V, _, _, A, R, E, D, hc, hs, hA, hB⟩ := stage k
  set F : Fin 3 → ℚ[X] := fun j => (twist^[k]) ((sF j).map (Int.castRingHom ℚ)) with hF
  have hirr : ∀ j, Irreducible (F j) := fun j => sF_irreducible j k
  have hne := hs.F_ne fun j => (hirr j).natDegree_pos
  have hco : ∀ i j, i ≠ j → IsCoprime (F i) (F j) := by
    intro i j hij
    refine (hirr i).coprime_iff_not_dvd.mpr fun hd => hne i j hij ?_
    exact eq_of_monic_of_associated (hs.monic i) (hs.monic j) ((hirr i).associated_of_dvd (hirr j) hd)
  have hBs : (Rᵀ * A * R)ᵀ = Rᵀ * A * R := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hs.symm, mul_assoc]
  refine ⟨V, inferInstance, inferInstance, toGraph A hs.symm hA, toGraph _ hBs hB, hc, ?_⟩
  rw [adj_toGraph, adj_toGraph]
  refine ⟨hs.cyclic.controllable, hs.cyclic_conj.controllable, hs.sameData hco, ⟨fun φ => ?_⟩,
    ⟨F 0, F 1, F 2, hirr 0, hirr 1, hirr 2, hs.monic 0, hs.monic 1, hs.monic 2,
      hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide), ?_, ?_, ?_, hs.charpoly⟩, ?_⟩
  rotate_left
  · have := sF_natDegree 0 k; rw [fT_length.1] at this; simp only [hF]; omega
  · have := sF_natDegree 1 k; rw [fT_length.2.1] at this; simp only [hF]; omega
  · have := sF_natDegree 2 k; rw [fT_length.2.2] at this; simp only [hF]; omega
  rotate_right
  · refine hs.not_perm φ.toEquiv fun i j => ?_
    have h : (Rᵀ * A * R) (φ i) (φ j) = 1 ↔ A i j = 1 := φ.map_rel_iff'
    change (Rᵀ * A * R) (φ i) (φ j) = A i j
    rcases hB.1 (φ i) (φ j) with a | a <;> rcases hA.1 i j with b | b <;> rw [a, b] at h ⊢ <;>
      simp at h
  · intro f K hf hd hsw
    have hF3 : A.charpoly = ∏ j, F j := by rw [hs.charpoly, Fin.prod_univ_three]
    have hfac : HasFactors A F E := ⟨fun j => ⟨hs.monic j, hirr j⟩, fun i j hij => by
      by_contra hn; exact hne i j hn hij, hF3, fun j => hs.isSpectralProjection hco j⟩
    rw [hF3] at hd
    obtain ⟨S, rfl⟩ := monic_dvd_prod hfac.1 Finset.univ f hf hd
    apply adj_injective
    rw [adj_toGraph]
    have hP := hfac.proj_set hs.symm
    have one : ∀ j, SingleSwitching A (F j) (adj K) → adj K = A := fun j h =>
      h.eq_of_obstructed (hs.comm j) (hs.isSpectralProjection hco j) (hs.obs j) hA.1 (adj_zeroOne K)
    have hsum : ∀ T : Finset (Fin 3), 1 - ∑ k ∈ T, E k = ∑ k ∈ Tᶜ, E k := fun T => by
      rw [← (hfac.facts hs.symm).1, ← Finset.sum_add_sum_compl T, add_sub_cancel_left]
    have co : ∀ T : Finset (Fin 3), SingleSwitching A (∏ k ∈ T, F k) (adj K) →
        SingleSwitching A (∏ k ∈ Tᶜ, F k) (adj K) := fun T h => h.compl (hP T) (by rw [hsum]; exact hP Tᶜ)
    have zero : SingleSwitching A (∏ k ∈ (∅ : Finset (Fin 3)), F k) (adj K) → adj K = A := fun h =>
      h.eq_of_zero (by simpa using hP ∅) hA.1 (adj_zeroOne K)
    have cases : ∀ T : Finset (Fin 3), T = ∅ ∨ Tᶜ = ∅ ∨ (∃ j, T = {j}) ∨ ∃ j, Tᶜ = {j} := by decide
    rcases cases S with h | h | ⟨j, h⟩ | ⟨j, h⟩
    · exact zero (h ▸ hsw)
    · exact zero (h ▸ co S hsw)
    · exact one j (by simpa [h] using hsw)
    · exact one j (by simpa [h] using co S hsw)

end LinkedSwitching
