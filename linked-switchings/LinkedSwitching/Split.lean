module

public import LinkedSwitching.Cyclic
public import LinkedSwitching.Twist
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # The invariant carried through the induction, and its consequences -/

namespace LinkedSwitching

open Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem commute_aeval {A M : Matrix V V ℚ} (h : Commute A M) (p : ℚ[X]) :
    Commute (aeval A p) M := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun k _ => (h.pow_left k).smul_left _

/-- A vertex whose diagonal entry in the projection is neither `0` nor `1`. -/
def Fractional (E : Matrix V V ℚ) (i : V) : Prop := E i i ≠ 0 ∧ E i i ≠ 1

/-- The obstruction: no diagonal entry is `1/2`, and every set of vertices whose boundary pairs
could be switched contains all fractional vertices or none. -/
def Obstructed (A E : Matrix V V ℚ) : Prop :=
  (∀ i, E i i ≠ 1 / 2) ∧
  ∀ W : V → Prop, (∀ i j, ¬ (W i ↔ W j) →
      E i j = 0 ∧ ((A - 2 • (A * E)) i j = 0 ∨ (A - 2 • (A * E)) i j = 1 ∨
        (A - 2 • (A * E)) i j = -1)) →
    ∀ i j, Fractional E i → Fractional E j → (W i ↔ W j)

/-- `A` splits by the projections `E k` belonging to the pairwise coprime factors `F k`, and `R` is
the sum of the `E k`, each with its columns multiplied by signs. -/
structure Split (A R : Matrix V V ℚ) (F : Fin 3 → ℚ[X]) (E : Fin 3 → Matrix V V ℚ)
    (D : Fin 3 → V → ℚ) : Prop where
  symm : Aᵀ = A
  det : IsUnit A
  cyclic : Cyclic A
  monic : ∀ k, (F k).Monic
  degree : (F 0).natDegree + (F 1).natDegree + (F 2).natDegree = Fintype.card V
  Esymm : ∀ k, (E k)ᵀ = E k
  comm : ∀ k, Commute (E k) A
  sum : E 0 + E 1 + E 2 = 1
  kill : ∀ k, aeval A (F k) * E k = 0
  sign : ∀ k v, D k v = 1 ∨ D k v = -1
  R_eq : R = E 0 * diagonal (D 0) + E 1 * diagonal (D 1) + E 2 * diagonal (D 2)
  R_orth : Rᵀ * R = 1
  R_one : R *ᵥ (1 : V → ℚ) = 1
  R_ne : ∃ i j, R i j ≠ 0 ∧ R i j ≠ 1
  obs : ∀ k, Obstructed A (E k)

/-- If each factor kills its projection and the projections sum to one, the product kills `A`. -/
theorem aeval_prod {A : Matrix V V ℚ} {F : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ}
    (sum : E 0 + E 1 + E 2 = 1) (kill : ∀ k, aeval A (F k) * E k = 0) :
    aeval A (F 0 * F 1 * F 2) = 0 := by
  have hc : ∀ p q : ℚ[X], aeval A p * aeval A q = aeval A q * aeval A p := fun p q => by
    rw [← map_mul, mul_comm, map_mul]
  rw [← mul_one (aeval A _), ← sum, mul_add, mul_add, map_mul, map_mul]
  have h0 : aeval A (F 0) * aeval A (F 1) * aeval A (F 2) * E 0 = 0 := by
    rw [← map_mul, ← map_mul, show F 0 * F 1 * F 2 = F 1 * F 2 * F 0 by ring, map_mul, mul_assoc,
      kill 0, mul_zero]
  have h1 : aeval A (F 0) * aeval A (F 1) * aeval A (F 2) * E 1 = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (aeval A (F 1)), hc (F 1), mul_assoc, kill 1]
    simp
  have h2 : aeval A (F 0) * aeval A (F 1) * aeval A (F 2) * E 2 = 0 := by
    rw [mul_assoc, kill 2, mul_zero]
  rw [h0, h1, h2]; simp

namespace Split

variable {A R : Matrix V V ℚ} {F : Fin 3 → ℚ[X]} {E : Fin 3 → Matrix V V ℚ} {D : Fin 3 → V → ℚ}

theorem charpoly (h : Split A R F E D) : A.charpoly = F 0 * F 1 * F 2 := by
  have hm := ((h.monic 0).mul (h.monic 1)).mul (h.monic 2)
  refine h.cyclic.charpoly_eq hm ?_ ?_
  · exact aeval_prod h.sum h.kill
  · rw [(((h.monic 0).mul (h.monic 1))).natDegree_mul (h.monic 2), (h.monic 0).natDegree_mul (h.monic 1),
      h.degree]

theorem F_ne (h : Split A R F E D) (hp : ∀ k, 0 < (F k).natDegree) : ∀ i j, i ≠ j → F i ≠ F j := by
  -- if two factors agree, a product of only two of them kills `A`
  have key : ∀ i j k : Fin 3, E i + E j + E k = 1 →
      (F i).natDegree + (F j).natDegree + (F k).natDegree = Fintype.card V → F i ≠ F j := by
    intro i j k hs hd he
    have h0 : aeval A (F i * F k) = 0 := by
      rw [← mul_one (aeval A _), ← hs, mul_add, mul_add]
      have hc : aeval A (F i * F k) = aeval A (F k) * aeval A (F i) := by rw [mul_comm, map_mul]
      have a1 : aeval A (F i * F k) * E i = 0 := by rw [hc, mul_assoc, h.kill i, mul_zero]
      have a2 : aeval A (F i * F k) * E j = 0 := by rw [hc, mul_assoc, he, h.kill j, mul_zero]
      have a3 : aeval A (F i * F k) * E k = 0 := by rw [map_mul, mul_assoc, h.kill k, mul_zero]
      rw [a1, a2, a3]; simp
    have h1 := h.cyclic.card_le ((h.monic i).mul (h.monic k)).ne_zero h0
    rw [(h.monic i).natDegree_mul (h.monic k)] at h1
    have := hp j
    omega
  have s := h.sum
  have d := h.degree
  have k01 := key 0 1 2 s d
  have k02 := key 0 2 1 (by rw [← s]; abel) (by omega)
  have k12 := key 1 2 0 (by rw [← s]; abel) (by omega)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact Ne.symm (by assumption)

/-- For coprime factors the `E k` are the spectral projections. -/
theorem fixed_iff (h : Split A R F E D) (hco : ∀ i j, i ≠ j → IsCoprime (F i) (F j)) (k : Fin 3)
    (x : V → ℚ) : E k *ᵥ x = x ↔ aeval A (F k) *ᵥ x = 0 := by
  constructor
  · intro hx
    rw [← hx, mulVec_mulVec, h.kill k, zero_mulVec]
  · intro hx
    have key : ∀ i j l : Fin 3, i ≠ j → i ≠ l → E i + E j + E l = 1 → aeval A (F i) *ᵥ x = 0 →
        E i *ᵥ x = x := by
      intro i j l hij hil hs hx
      have hc : IsCoprime (F i) (F j * F l) := (hco i j hij).mul_right (hco i l hil)
      obtain ⟨a, b, hab⟩ := hc
      set y := E j *ᵥ x + E l *ᵥ x with hy
      have hyx : E i *ᵥ x + y = x := by
        rw [hy, ← add_assoc, ← add_mulVec, ← add_mulVec, hs, one_mulVec]
      have hcomm : ∀ m, Commute (aeval A (F i)) (E m) := fun m =>
        commute_aeval (h.comm m).symm (F i)
      have h1 : aeval A (F i) *ᵥ y = 0 := by
        rw [hy, mulVec_add, mulVec_mulVec, mulVec_mulVec, (hcomm j).eq, (hcomm l).eq,
          ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero, add_zero]
      have h2 : aeval A (F j * F l) *ᵥ y = 0 := by
        have e1 : aeval A (F j * F l) * E j = 0 := by
          rw [mul_comm, map_mul, mul_assoc, h.kill j, mul_zero]
        have e2 : aeval A (F j * F l) * E l = 0 := by rw [map_mul, mul_assoc, h.kill l, mul_zero]
        rw [hy, mulVec_add, mulVec_mulVec, mulVec_mulVec, e1, e2, zero_mulVec, add_zero]
      have h3 : y = 0 := by
        have e := congrArg (fun p => aeval A p *ᵥ y) hab
        simp only [map_add, map_mul (aeval A) a, map_mul (aeval A) b, add_mulVec, map_one,
          one_mulVec] at e
        rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h2, mulVec_zero, mulVec_zero, add_zero] at e
        exact e.symm
      rw [h3, add_zero] at hyx
      exact hyx
    have s := h.sum
    fin_cases k
    · exact key 0 1 2 (by decide) (by decide) s hx
    · exact key 1 0 2 (by decide) (by decide) (by rw [← s]; abel) hx
    · exact key 2 0 1 (by decide) (by decide) (by rw [← s]; abel) hx

theorem idem (h : Split A R F E D) (hco : ∀ i j, i ≠ j → IsCoprime (F i) (F j)) (k : Fin 3) :
    E k * E k = E k := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, h.fixed_iff hco, mulVec_mulVec, h.kill, zero_mulVec]

theorem isSpectralProjection (h : Split A R F E D) (hco : ∀ i j, i ≠ j → IsCoprime (F i) (F j))
    (k : Fin 3) : IsSpectralProjection A (F k) (E k) :=
  ⟨h.Esymm k, h.idem hco k, h.fixed_iff hco k⟩

end Split

/-- An orthogonal projection is determined by the vectors it fixes. -/
theorem IsSpectralProjection.unique {A E E' : Matrix V V ℚ} {f : ℚ[X]}
    (h : IsSpectralProjection A f E) (h' : IsSpectralProjection A f E') : E = E' := by
  have a : ∀ {P Q : Matrix V V ℚ}, IsSpectralProjection A f P → IsSpectralProjection A f Q →
      P * Q = Q := by
    intro P Q hP hQ
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, hP.2.2, ← hQ.2.2, mulVec_mulVec, hQ.2.1]
  have h1 := a h h'
  have h2 := congrArg transpose (a h' h)
  rw [transpose_mul, h.1, h'.1] at h2
  rw [← h2, h1]

/-- A single switching changes nothing if the factor is obstructed. -/
theorem SingleSwitching.eq_of_obstructed {A B E : Matrix V V ℚ} {f : ℚ[X]}
    (hc : Commute E A) (hE : IsSpectralProjection A f E) (ho : Obstructed A E)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (h : SingleSwitching A f B) : B = A := by
  obtain ⟨E', W, d, hE', hd, hin, hout⟩ := h
  obtain rfl := hE.unique hE'
  have hW : ∀ i j, ¬ (W i ↔ W j) →
      E i j = 0 ∧ ((A - 2 • (A * E)) i j = 0 ∨ (A - 2 • (A * E)) i j = 1 ∨
        (A - 2 • (A * E)) i j = -1) := by
    intro i j hij
    obtain ⟨h0, h1⟩ := hout i j hij
    refine ⟨h0, ?_⟩
    rw [← h1]
    rcases hd i with a | a <;> rcases hd j with b | b <;> rcases hB i j with c | c <;>
      simp [a, b, c]
  have hsame := ho.2 W hW
  -- rows of non-fractional vertices are zero or a unit vector
  have hrow : ∀ i, ¬ Fractional E i → ∀ j, j ≠ i → E i j = 0 := by
    intro i hi j hj
    have hsq : ∑ l, E i l * E i l = E i i := by
      conv_rhs => rw [← hE.2.1, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← congrFun (congrFun hE.1 l) i, transpose_apply]
    have hii : E i i * E i i = E i i := by
      unfold Fractional at hi
      by_cases h0 : E i i = 0
      · simp [h0]
      · have : E i i = 1 := by by_contra h1; exact hi ⟨h0, h1⟩
        simp [this]
    have hrest : ∑ l ∈ Finset.univ.erase i, E i l * E i l = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun l => E i l * E i l) (Finset.mem_univ i)
      rw [hsq, hii] at this
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (E i l))).mp hrest j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact mul_self_eq_zero.mp this
  have hval : ∀ i, ¬ Fractional E i → E i i = 0 ∨ E i i = 1 := by
    intro i hi
    unfold Fractional at hi
    by_contra hh
    push Not at hh
    exact hi hh
  have hAE : ∀ i j, ¬ Fractional E i ∨ ¬ Fractional E j →
      (A - 2 • (A * E)) i j = A i j ∨ (A - 2 • (A * E)) i j = -A i j := by
    have colj : ∀ i j, ¬ Fractional E j → (A * E) i j = A i j * E j j := by
      intro i j hj
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro l _ hl
        rw [show E l j = E j l from by rw [← congrFun (congrFun hE.1 j) l, transpose_apply],
          hrow j hj l hl, mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have rowi : ∀ i j, ¬ Fractional E i → (A * E) i j = E i i * A i j := by
      intro i j hi
      rw [← hc.eq, Matrix.mul_apply, Finset.sum_eq_single i]
      · intro l _ hl
        rw [hrow i hi l hl, zero_mul]
      · intro hj'; exact absurd (Finset.mem_univ i) hj'
    intro i j hij
    rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]
    rcases hij with hi | hj
    · rw [rowi i j hi]
      rcases hval i hi with e | e <;> rw [e]
      · left; simp
      · right; push_cast; ring
    · rw [colj i j hj]
      rcases hval j hj with e | e <;> rw [e]
      · left; simp
      · right; push_cast; ring
  have habs : ∀ i j, d i * d j * B i j = A i j ∨ d i * d j * B i j = -A i j → B i j = A i j := by
    intro i j hij
    rcases hd i with a | a <;> rcases hd j with b | b <;> rcases hB i j with c | c <;>
      rcases hA i j with e | e <;> rw [a, b, c, e] at hij <;> rw [c, e] <;> norm_num at hij
  ext i j
  apply habs
  by_cases hij : W i ↔ W j
  · exact Or.inl (hin i j hij)
  · rw [(hout i j hij).2]
    apply hAE
    by_contra hh
    push Not at hh
    exact hij (hsame i j hh.1 hh.2)

end LinkedSwitching
