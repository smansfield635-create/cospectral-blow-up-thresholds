module

public import LinkedSwitching.Mate
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-! All graphs with the same data, for any number of irreducible factors. -/
namespace LinkedSwitching
open Matrix Polynomial Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Entries of `h(A)` from the adjugate of `x - A` -/

/-- the quotient of `h(x) - h(M)` by `x - M` -/
noncomputable def quo (p : ℚ[X]) (M : Matrix V V ℚ) : Matrix V V ℚ[X] :=
  ∑ i ∈ range (p.natDegree + 1), (C (p.coeff i)) • ∑ j ∈ range i, (X ^ j : ℚ[X]) • ((M ^ (i - 1 - j)).map C)

theorem charmatrix_mul_quo (p : ℚ[X]) (M : Matrix V V ℚ) :
    charmatrix M * quo p M = p • (1 : Matrix V V ℚ[X]) - (aeval M p).map C := by
  let x : Matrix V V ℚ[X] := (X : ℚ[X]) • 1
  let y : Matrix V V ℚ[X] := (C : ℚ →+* ℚ[X]).mapMatrix M
  have hxy : Commute x y := (Commute.one_left y).smul_left X
  have hch : charmatrix M = x - y := by
    change scalar V X - _ = _
    rw [scalar_apply, ← smul_one_eq_diagonal]
  have hterm : ∀ i, (x - y) * ∑ j ∈ range i, (X ^ j : ℚ[X]) • ((M ^ (i - 1 - j)).map C)
      = x ^ i - y ^ i := by
    intro i
    rw [← hxy.mul_geom_sum₂ i]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have e1 : x ^ j = (X ^ j : ℚ[X]) • (1 : Matrix V V ℚ[X]) := by
      simp only [x, smul_pow, one_pow]
    have e2 : y ^ (i - 1 - j) = (M ^ (i - 1 - j)).map C := by
      simp only [y]; rw [← map_pow]; rfl
    rw [e1, e2, smul_mul_assoc, one_mul]
  rw [hch, quo, mul_sum]
  have e : ∀ i ∈ range (p.natDegree + 1),
      (x - y) * (C (p.coeff i) • ∑ j ∈ range i, (X ^ j : ℚ[X]) • ((M ^ (i - 1 - j)).map C))
      = (C (p.coeff i) * X ^ i) • (1 : Matrix V V ℚ[X]) - (C : ℚ →+* ℚ[X]).mapMatrix (p.coeff i • M ^ i) := by
    intro i _
    rw [mul_smul_comm, hterm, smul_sub]
    congr 1
    · simp only [x, smul_pow, one_pow, smul_smul]
    · simp only [y]; rw [← map_pow]
      ext a b
      simp
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_smul, ← map_sum, ← aeval_eq_sum_range]
  have e' : ∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * X ^ i = p := by
    simp_rw [C_mul_X_pow_eq_monomial]
    exact (as_sum_range p).symm
  rw [e']; rfl

theorem adjugate_eq_quo (M : Matrix V V ℚ) : adjugate (charmatrix M) = quo M.charpoly M := by
  have h1 := charmatrix_mul_quo M.charpoly M
  rw [aeval_self_charpoly, Matrix.map_zero _ C_0, sub_zero] at h1
  have h2 : charmatrix M * adjugate (charmatrix M) = M.charpoly • (1 : Matrix V V ℚ[X]) := mul_adjugate _
  have h3 : charmatrix M * (adjugate (charmatrix M) - quo M.charpoly M) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  have h4 : M.charpoly • (adjugate (charmatrix M) - quo M.charpoly M) = 0 := by
    have := congrArg (fun N => adjugate (charmatrix M) * N) h3
    simp only [mul_zero] at this
    rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
    exact this
  exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left M.charpoly_monic.ne_zero)

theorem csum {ι : Type*} (s : Finset ι) (F : ι → ℚ[X]) (c : ℕ) : (∑ i ∈ s, F i).coeff c = ∑ i ∈ s, (F i).coeff c :=
  map_sum (Polynomial.lcoeff ℚ c) F s

theorem adjugate_coeff (M : Matrix V V ℚ) (i j : V) (c : ℕ) :
    (adjugate (charmatrix M) i j).coeff c = ∑ a ∈ range (Fintype.card V + 1), M.charpoly.coeff a *
      if c < a then (M ^ (a - 1 - c)) i j else 0 := by
  rw [adjugate_eq_quo, quo, charpoly_natDegree_eq_dim]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [csum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_C_mul, csum]
  congr 1
  simp only [coeff_X_pow_mul', coeff_C]
  split_ifs with h
  · rw [sum_eq_single c]
    · simp
    · intro b _ hb
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
    · intro h'; exact absurd (mem_range.2 h) h'
  · refine sum_eq_zero fun b hb => ?_
    have := mem_range.1 hb
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

theorem adjugate_degree (M : Matrix V V ℚ) (i j : V) :
    (adjugate (charmatrix M) i j).degree < (Fintype.card V : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro c hc
  rw [adjugate_coeff]
  refine sum_eq_zero fun a ha => ?_
  have := mem_range.1 ha
  rw [ite_eq_right (by omega), mul_zero]

theorem adjugate_top (M : Matrix V V ℚ) (i j : V) :
    (adjugate (charmatrix M) i j).coeff (Fintype.card V - 1) = (1 : Matrix V V ℚ) i j := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
  rw [adjugate_coeff, sum_eq_single (Fintype.card V)]
  · have : M.charpoly.coeff (Fintype.card V) = 1 := by
      have := M.charpoly_monic.coeff_natDegree
      rwa [charpoly_natDegree_eq_dim] at this
    rw [this, ite_eq_left (by omega), show Fintype.card V - 1 - (Fintype.card V - 1) = 0 by omega, pow_zero, one_mul]
  · intro a ha hne
    have := mem_range.1 ha
    rw [ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- The entry of `h(A)` is the top coefficient of `h * adj(x - A)` modulo the characteristic polynomial. -/
theorem coeff_mod (M : Matrix V V ℚ) (h : ℚ[X]) (i j : V) :
    ((h * adjugate (charmatrix M) i j) %ₘ M.charpoly).coeff (Fintype.card V - 1) = aeval M h i j := by
  have h1 : M.charpoly • quo h M = h • adjugate (charmatrix M) - adjugate (charmatrix M) * (aeval M h).map C := by
    have e : adjugate (charmatrix M) * (charmatrix M * quo h M)
        = adjugate (charmatrix M) * (h • (1 : Matrix V V ℚ[X]) - (aeval M h).map C) := by rw [charmatrix_mul_quo]
    rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one] at e
    exact e
  have h2 : M.charpoly * quo h M i j = h * adjugate (charmatrix M) i j
      - (adjugate (charmatrix M) * (aeval M h).map C) i j := congrFun (congrFun h1 i) j
  have h3 : h * adjugate (charmatrix M) i j
      = (adjugate (charmatrix M) * (aeval M h).map C) i j + M.charpoly * quo h M i j := by
    rw [h2]; ring
  have h4 : (adjugate (charmatrix M) * (aeval M h).map C) i j
      = ∑ l, adjugate (charmatrix M) i l * C (aeval M h l j) := rfl
  have h5 : ((adjugate (charmatrix M) * (aeval M h).map C) i j).degree < M.charpoly.degree := by
    rw [charpoly_degree_eq_dim, h4]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 fun l _ => ?_)
    · exact WithBot.bot_lt_coe _
    · refine lt_of_le_of_lt ?_ (adjugate_degree M i l)
      rw [mul_comm, ← smul_eq_C_mul]
      exact degree_smul_le _ _
  rw [h3, add_modByMonic, (modByMonic_eq_zero_iff_dvd M.charpoly_monic).2 (dvd_mul_right _ _), add_zero,
    (modByMonic_eq_self_iff M.charpoly_monic).2 h5, h4, csum]
  simp only [coeff_mul_C, adjugate_top, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-! ### Symmetric singular matrices -/
section field
variable {K : Type*} [Field K]

theorem kernel_prop {T : Matrix V V K} {a b : V} (h : adjugate T a b ≠ 0) {x y : V → K} (hx : T *ᵥ x = 0)
    (hy : T *ᵥ y = 0) (l : V) : y a * x l = x a * y l := by
  let z : V → K := fun l => y a * x l - x a * y l
  have hz : T *ᵥ z = 0 := by
    have : z = y a • x - x a • y := by funext l; simp [z]
    rw [this, mulVec_sub, mulVec_smul, mulVec_smul, hx, hy]; simp
  have hz' : (T.updateRow b (Pi.single a 1)) *ᵥ z = 0 := by
    funext i
    by_cases e : i = b
    · subst e
      simp only [mulVec, updateRow_self, single_dotProduct, one_mul, Pi.zero_apply, z]; ring
    · have := congrFun hz i
      simpa only [mulVec, updateRow_ne e] using this
  rw [adjugate_apply] at h
  have := eq_zero_of_mulVec_eq_zero h hz'
  exact sub_eq_zero.1 (congrFun this l)

theorem adj_prop {T : Matrix V V K} (h0 : T.det = 0) {a b : V} (h : adjugate T a b ≠ 0) (c d l : V) :
    adjugate T a d * adjugate T l c = adjugate T a c * adjugate T l d := by
  have hk : ∀ c, T *ᵥ (fun l => adjugate T l c) = 0 := by
    intro c
    have := mul_adjugate T
    rw [h0, zero_smul] at this
    funext i; exact congrFun (congrFun this i) c
  exact kernel_prop h (hk c) (hk d) l

/-- Two symmetric singular matrices whose adjugates have the same diagonal: the adjugates agree up to signs. -/
theorem exists_signs [Algebra ℚ K] {T S : Matrix V V K} (hT : T.det = 0) (hS : S.det = 0) (sT : Tᵀ = T) (sS : Sᵀ = S)
    (hd : ∀ i, adjugate T i i = adjugate S i i) :
    ∃ e : V → ℚ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ i j, adjugate S i j = algebraMap ℚ K (e i * e j) * adjugate T i j := by
  have sym : ∀ {T : Matrix V V K}, Tᵀ = T → ∀ i j, adjugate T i j = adjugate T j i := by
    intro T h i j
    have := adjugate_transpose T
    rw [h] at this
    exact congrFun (congrFun this j) i
  have zero : ∀ {T : Matrix V V K}, T.det = 0 → Tᵀ = T → (∀ i, adjugate T i i = 0) → ∀ i j, adjugate T i j = 0 := by
    intro T h s z i j
    by_contra hne
    have := adj_prop h hne j i j
    rw [z i, z j, sym s j i] at this
    exact hne (by simpa using this.symm)
  by_cases hz : ∀ i, adjugate T i i = 0
  · refine ⟨fun _ => 1, fun _ => .inl rfl, fun i j => ?_⟩
    rw [zero hT sT hz, zero hS sS fun i => (hd i).symm.trans (hz i), mul_zero]
  push Not at hz
  obtain ⟨r, hr⟩ := hz
  have hr' : adjugate S r r ≠ 0 := hd r ▸ hr
  have sq : ∀ i, adjugate S i r = adjugate T i r ∨ adjugate S i r = - adjugate T i r := by
    intro i
    have h1 := adj_prop hT hr i r i
    have h2 := adj_prop hS hr' i r i
    rw [sym sT r i] at h1
    rw [sym sS r i, ← hd, ← hd, h1] at h2
    exact mul_self_eq_mul_self_iff.1 h2.symm
  classical
  refine ⟨fun i => if adjugate S i r = adjugate T i r then 1 else -1, fun i => by dsimp only; split_ifs <;> simp,
    fun i j => ?_⟩
  have key : ∀ i, adjugate S i r = algebraMap ℚ K (if adjugate S i r = adjugate T i r then 1 else -1) * adjugate T i r := by
    intro i
    split_ifs with h
    · simp [h]
    · simp [(sq i).resolve_left h]
  have h1 := adj_prop hT hr j r i
  have h2 := adj_prop hS hr' j r i
  rw [sym sT r j] at h1
  rw [sym sS r j] at h2
  refine mul_left_cancel₀ hr' ?_
  rw [h2, key i, key j, ← hd, map_mul]
  linear_combination (-(algebraMap ℚ K (if adjugate S i r = adjugate T i r then 1 else -1)) *
    (algebraMap ℚ K (if adjugate S j r = adjugate T j r then 1 else -1))) * h1
end field

/-! ### One factor -/
theorem factor_signs {A B : Matrix V V ℚ} (hA : Aᵀ = A) (hB : Bᵀ = B) (h : SameData A B) {f g : ℚ[X]}
    (hf : Irreducible f) (hfg : A.charpoly = f * g) :
    ∃ e : V → ℚ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ (q : ℚ[X]) (i j : V), aeval B (g * q) i j = e i * e j * aeval A (g * q) i j := by
  have : Fact (Irreducible f) := ⟨hf⟩
  let φ := AdjoinRoot.mk f
  have hmap : ∀ M : Matrix V V ℚ, adjugate ((charmatrix M).map φ) = (adjugate (charmatrix M)).map φ := fun M =>
    (RingHom.map_adjugate φ (charmatrix M)).symm
  have hdet : ∀ M : Matrix V V ℚ, f ∣ M.charpoly → ((charmatrix M).map φ).det = 0 := by
    intro M hM
    have : ((charmatrix M).map φ).det = φ M.charpoly := (RingHom.map_det φ (charmatrix M)).symm
    rw [this]; exact AdjoinRoot.mk_eq_zero.2 hM
  have hsym : ∀ M : Matrix V V ℚ, Mᵀ = M → ((charmatrix M).map φ)ᵀ = (charmatrix M).map φ := by
    intro M hM
    rw [← transpose_map, ← charmatrix_transpose, hM]
  obtain ⟨e, he, hs⟩ := exists_signs (K := AdjoinRoot f) (hdet A (hfg ▸ dvd_mul_right f g))
    (hdet B (by rw [← h.1, hfg]; exact dvd_mul_right f g)) (hsym A hA) (hsym B hB) (fun i => by
      rw [hmap, hmap, map_apply, map_apply, ← charpoly_deleteVertex, ← charpoly_deleteVertex, h.2 i])
  refine ⟨e, he, fun q i j => ?_⟩
  have h1 := hs i j
  rw [hmap, hmap, map_apply, map_apply] at h1
  have h2 : f ∣ adjugate (charmatrix B) i j - C (e i * e j) * adjugate (charmatrix A) i j := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, sub_eq_zero]
    exact h1
  obtain ⟨u, hu⟩ := h2
  rw [← coeff_mod B, ← coeff_mod A, ← h.1]
  have h3 : g * q * adjugate (charmatrix B) i j
      = (e i * e j) • (g * q * adjugate (charmatrix A) i j) + A.charpoly * (q * u) := by
    rw [smul_eq_C_mul, hfg, eq_add_of_sub_eq hu]; ring
  rw [h3, add_modByMonic, (modByMonic_eq_zero_iff_dvd A.charpoly_monic).2 (dvd_mul_right _ _), add_zero,
    smul_modByMonic]
  rw [smul_eq_C_mul, coeff_C_mul]

/-! ### The projections as polynomials in `A` -/
section factors
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix V V ℚ} {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ}

theorem exists_poly_of [Nonempty V] (h1 : ∀ k, (f k).Monic ∧ Irreducible (f k)) (h2 : Function.Injective f)
    (h3 : A.charpoly = ∏ k, f k) : ∃ a : ι → ℚ[X],
    ∑ k, (∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k = 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    have h2 := charpoly_natDegree_eq_dim A
    rw [h3] at h2
    simp only [univ_eq_empty, prod_empty, natDegree_one] at h2
    exact Fintype.card_ne_zero h2.symm
  · have hco : Pairwise (Function.onFun IsCoprime f) := by
      intro i j hij
      refine (h1 i).2.coprime_iff_not_dvd.2 fun hd => hij (h2 ?_)
      exact eq_of_monic_of_associated (h1 i).1 (h1 j).1 ((h1 i).2.associated_of_dvd (h1 j).2 hd)
    obtain ⟨μ, hμ⟩ := exists_sum_eq_one_iff_pairwise_coprime'.2 hco
    refine ⟨μ, ?_⟩
    rw [← hμ]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm]

theorem HasFactors.exists_poly [Nonempty V] (h : HasFactors A f E) : ∃ a : ι → ℚ[X],
    ∑ k, (∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k = 1 := exists_poly_of h.1 h.2.1 h.2.2.1

theorem aeval_symm (hA : Aᵀ = A) (p : ℚ[X]) : (aeval A p)ᵀ = aeval A p := by
  rw [aeval_eq_sum_range, transpose_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [transpose_smul, transpose_pow, hA]

theorem HasFactors.split (h : HasFactors A f E) (k : ι) : A.charpoly = f k * ∏ j ∈ ({k}ᶜ : Finset ι), f j := by
  rw [h.2.2.1, Fintype.prod_eq_mul_prod_compl k]

/-- The projections are polynomials in `A`. -/
theorem isProj (hA : Aᵀ = A) (h : A.charpoly = ∏ k, f k) {a : ι → ℚ[X]}
    (ha : ∑ k, (∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k = 1) (k : ι) :
    IsSpectralProjection A (f k) (aeval A ((∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k)) := by
  have split : ∀ k, A.charpoly = f k * ∏ j ∈ ({k}ᶜ : Finset ι), f j := fun k => by
    rw [h, Fintype.prod_eq_mul_prod_compl k]
  have zero : ∀ q : ℚ[X], A.charpoly ∣ q → aeval A q = 0 := by
    rintro _ ⟨r, rfl⟩
    rw [map_mul, aeval_self_charpoly, zero_mul]
  have dv : ∀ j, j ≠ k → f k ∣ ∏ i ∈ ({j}ᶜ : Finset ι), f i := fun j hj => dvd_prod_of_mem f (by simpa using hj.symm)
  have sum : ∑ j, aeval A ((∏ i ∈ ({j}ᶜ : Finset ι), f i) * a j) = 1 := by
    rw [← map_sum, ha, map_one]
  refine ⟨aeval_symm hA _, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · conv_rhs => rw [← mul_one (aeval A ((∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k)), ← sum, mul_sum]
    rw [sum_eq_single k]
    · intro j _ hj
      rw [← map_mul]
      apply zero
      obtain ⟨r, hr⟩ := dv j hj
      rw [split k, hr]
      exact ⟨a k * r * a j, by ring⟩
    · simp
  · rw [← hx, mulVec_mulVec, ← map_mul, zero _ ⟨a k, by rw [split k]; ring⟩, zero_mulVec]
  · conv_rhs => rw [← one_mulVec x, ← sum, sum_mulVec]
    rw [sum_eq_single k]
    · intro j _ hj
      obtain ⟨r, hr⟩ := dv j hj
      rw [hr, show f k * r * a j = (r * a j) * f k by ring, map_mul, ← mulVec_mulVec, hx, mulVec_zero]
    · simp

theorem HasFactors.proj (hA : Aᵀ = A) (h : HasFactors A f E) {a : ι → ℚ[X]}
    (ha : ∑ k, (∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k = 1) (k : ι) :
    E k = aeval A ((∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k) :=
  (h.2.2.2 k).unique (isProj hA h.2.2.1 ha k)

theorem HasFactors.facts (hA : Aᵀ = A) (h : HasFactors A f E) :
    ∑ k, E k = 1 ∧ (∀ j k, j ≠ k → E j * E k = 0) ∧ ∀ k, Commute A (E k) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨a, ha⟩ := h.exists_poly
  have hp := h.proj hA ha
  refine ⟨?_, fun j k hjk => ?_, fun k => ?_⟩
  · simp only [hp]
    rw [← map_sum, ha, map_one]
  · rw [hp, hp, ← map_mul]
    have : f k ∣ ∏ i ∈ ({j}ᶜ : Finset ι), f i := dvd_prod_of_mem f (by simpa using hjk.symm)
    obtain ⟨r, hr⟩ := this
    have e : (∏ i ∈ ({j}ᶜ : Finset ι), f i) * a j * ((∏ i ∈ ({k}ᶜ : Finset ι), f i) * a k)
        = A.charpoly * (r * a j * a k) := by rw [h.split k, hr]; ring
    rw [e, map_mul, aeval_self_charpoly, zero_mul]
  · rw [hp]
    exact (commute_aeval (Commute.refl A) _).symm
end factors

/-- the sum of the matrices `M k`, each with signs `D k` on both sides -/
theorem signed_apply {ι : Type*} [Fintype ι] (D : ι → V → ℚ) (M : ι → Matrix V V ℚ) (i j : V) :
    (∑ k, diagonal (D k) * M k * diagonal (D k)) i j = ∑ k, D k i * D k j * M k i j := by
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, diagonal_mul]; ring

theorem criterion_iff {ι : Type*} [Fintype ι] {A B : Matrix V V ℚ} {f : ι → ℚ[X]} {E : ι → Matrix V V ℚ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (h : HasFactors A f E) : SameData A B ↔ SignedSum A E B := by
  classical
  constructor
  · intro hs
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨fun _ _ => 1, fun _ _ => .inl rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    obtain ⟨a, ha⟩ := h.exists_poly
    have hp := h.proj hA ha
    have hsg := fun k => factor_signs hA hB hs (h.1 k).2 (h.split k)
    choose D hD hq using hsg
    refine ⟨D, hD, ?_, ?_⟩
    · ext i j
      rw [signed_apply]
      have : (1 : Matrix V V ℚ) = aeval B (∑ k, (∏ j ∈ ({k}ᶜ : Finset ι), f j) * a k) := by rw [ha, map_one]
      rw [this, map_sum, Matrix.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [hq, ← hp]
    · ext i j
      rw [signed_apply]
      have : B = aeval B (∑ k, (∏ j ∈ ({k}ᶜ : Finset ι), f j) * (a k * X)) := by
        simp only [← mul_assoc]
        rw [← sum_mul, ha, one_mul, aeval_X]
      conv_lhs => rw [this, map_sum, Matrix.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [hq, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, ← hp]
  · rintro ⟨D, hD, h1, h2⟩
    obtain ⟨f1, f2, f3⟩ := h.facts hA
    have dd : ∀ k, diagonal (D k) * diagonal (D k) = (1 : Matrix V V ℚ) := by
      intro k
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      rcases hD k i with e | e <;> simp [e]
    have id : ∀ k, E k * E k = E k := fun k => (h.2.2.2 k).2.1
    let Q : Matrix V V ℚ := ∑ k, diagonal (D k) * E k
    have hQt : Qᵀ = ∑ k, E k * diagonal (D k) := by
      simp only [Q, transpose_sum, transpose_mul, diagonal_transpose, (h.2.2.2 _).1]
    have key : ∀ M : Matrix V V ℚ, (∀ k, Commute M (E k)) →
        Q * M * Qᵀ = ∑ k, diagonal (D k) * (M * E k) * diagonal (D k) := by
      intro M hM
      rw [hQt]
      simp only [Q, sum_mul, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_eq_single k]
      · calc diagonal (D k) * E k * M * (E k * diagonal (D k))
            = diagonal (D k) * (E k * M) * E k * diagonal (D k) := by simp only [mul_assoc]
          _ = diagonal (D k) * (M * (E k * E k)) * diagonal (D k) := by rw [← (hM k).eq]; simp only [mul_assoc]
          _ = _ := by rw [id]
      · intro j _ hj
        calc diagonal (D j) * E j * M * (E k * diagonal (D k))
            = diagonal (D j) * (E j * M) * E k * diagonal (D k) := by simp only [mul_assoc]
          _ = diagonal (D j) * (M * (E j * E k)) * diagonal (D k) := by rw [← (hM j).eq]; simp only [mul_assoc]
          _ = 0 := by rw [f2 j k hj]; simp
      · simp
    have hQ : Q * Qᵀ = 1 := by
      have := key 1 fun k => Commute.one_left _
      simp only [mul_one, one_mul] at this
      rw [this, ← h1]
    have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
    have hBQ : B = Q * A * Qᵀ := by rw [key A f3, ← h2]
    have hpow : ∀ m : ℕ, B ^ m = Q * A ^ m * Qᵀ := by
      intro m
      induction m with
      | zero => simp [hQ]
      | succ m ih =>
        rw [pow_succ, ih, hBQ, pow_succ]
        calc Q * A ^ m * Qᵀ * (Q * A * Qᵀ) = Q * A ^ m * (Qᵀ * Q) * A * Qᵀ := by simp only [mul_assoc]
          _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have hch : A.charpoly = B.charpoly := by
      rw [hBQ, Matrix.charpoly_mul_comm, ← mul_assoc, hQ', one_mul]
    refine ⟨hch, fun v => ?_⟩
    rw [charpoly_deleteVertex, charpoly_deleteVertex]
    refine adjugate_charmatrix_eq hch v fun m => ?_
    rw [hpow, key _ fun k => (f3 k).pow_left m, signed_apply]
    conv_lhs => rw [← mul_one (A ^ m), ← f1, mul_sum, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rcases hD k v with e | e <;> simp [e]
end LinkedSwitching
