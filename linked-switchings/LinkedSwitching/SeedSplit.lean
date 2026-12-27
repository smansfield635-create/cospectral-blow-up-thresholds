module

public import LinkedSwitching.Seed

@[expose] public section

/-! # The seed graph satisfies the invariant: from tables to matrices -/

namespace LinkedSwitching

open Matrix Polynomial

theorem qmat_apply (L : List (List ℤ)) (i j : Fin 41) : qmat L i j = (ent L i j : ℚ) := rfl

theorem qmat_transpose (L : List (List ℤ)) (h : ∀ i j : Fin 41, ent L i j = ent L j i) :
    (qmat L)ᵀ = qmat L := by
  ext i j; rw [transpose_apply, qmat_apply, qmat_apply, h j i]

theorem qmat_mul (L M : List (List ℤ)) (hL : ∀ i : Fin 41, (rw' L i).length ≤ 41)
    (hM : ∀ i j : Fin 41, ent M i j = ent M j i) (i j : Fin 41) :
    (qmat L * qmat M) i j = (dot (rw' L i) (rw' M j) : ℚ) := by
  rw [← mat_mul L M hL hM, Matrix.mul_apply, Matrix.mul_apply]
  push_cast
  rfl

/-- The vector with the listed entries. -/
def qv (v : List ℤ) : Fin 41 → ℚ := fun i => (v.getD i 0 : ℚ)

theorem qv_ones : qv ones = 1 := by
  have h : ∀ i : Fin 41, ones.getD i 0 = 1 := by decide +kernel
  funext i; simp only [qv, h i]; simp

theorem getD_padd : ∀ (l m : List ℤ) (i : ℕ), (padd l m).getD i 0 = l.getD i 0 + m.getD i 0
  | [], m, i => by simp [padd]
  | a :: l, [], i => by simp [padd]
  | a :: l, b :: m, 0 => by simp [padd]
  | a :: l, b :: m, i + 1 => by
    have := getD_padd l m i
    simpa [padd] using this

theorem getD_map' {α β : Type*} (f : α → β) (d : α) (l : List α) (i : ℕ) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem getD_smul (c : ℤ) (l : List ℤ) (i : ℕ) : (l.map (c * ·)).getD i 0 = c * l.getD i 0 := by
  have := getD_map' (c * ·) 0 l i
  simpa using this

theorem getD_tv (L : List (List ℤ)) (v : List ℤ) (i : ℕ) :
    (tv L v).getD i 0 = dot (rw' L i) v := by
  have := getD_map' (fun r => dot r v) [] L i
  have h0 : dot [] v = 0 := by cases v <;> rfl
  rw [h0] at this
  exact this

theorem qv_tv (L : List (List ℤ)) (hL : ∀ i : Fin 41, (rw' L i).length ≤ 41) (v : List ℤ) :
    qv (tv L v) = qmat L *ᵥ qv v := by
  funext i
  rw [qv, getD_tv, dot_eq 41 _ _ (hL i), mulVec, dotProduct]
  push_cast
  rfl

theorem qv_hv (L : List (List ℤ)) (hL : ∀ i : Fin 41, (rw' L i).length ≤ 41) (w : List ℤ) :
    ∀ l : List ℤ, qv (hv L w l) =
      aeval (qmat L) ((toPoly l).map (Int.castRingHom ℚ)) *ᵥ qv w
  | [] => by
    have : qv [] = 0 := by funext i; simp [qv]
    simp [hv, toPoly, this]
  | c :: l => by
    have h1 : qv (hv L w (c :: l)) = (c : ℚ) • qv w + qv (tv L (hv L w l)) := by
      funext i
      simp only [qv, hv, getD_padd, getD_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [h1, qv_tv L hL, qv_hv L hL w l, toPoly]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_add,
      map_mul, aeval_C, aeval_X, add_mulVec, mulVec_mulVec]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    rfl

theorem qv_eq_zero {l : List ℤ} (h : zeroMod 0 l = true) : qv l = 0 := by
  funext i
  have key : ∀ (l : List ℤ) (i : ℕ), zeroMod 0 l = true → l.getD i 0 = 0 := by
    intro l
    induction l with
    | nil => intro i _; simp
    | cons a l ih =>
      intro i h
      simp only [zeroMod, List.all_cons, Bool.and_eq_true, beq_iff_eq, Int.emod_zero] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using ih i (by simpa [zeroMod] using h.2)
  rw [qv, key l i h]; simp

/-- The adjacency matrix of the seed. -/
noncomputable def sA : Matrix (Fin 41) (Fin 41) ℚ := qmat Data.A
/-- The adjacency matrix of its mate. -/
noncomputable def sB : Matrix (Fin 41) (Fin 41) ℚ := qmat Data.B
/-- The orthogonal matrix. -/
noncomputable def sR : Matrix (Fin 41) (Fin 41) ℚ := (1 / 4 : ℚ) • qmat Data.R4
/-- The projections. -/
noncomputable def sE (k : Fin 3) : Matrix (Fin 41) (Fin 41) ℚ := (1 / 40 : ℚ) • qmat (eT k)
/-- The signs. -/
noncomputable def sD (k : Fin 3) (v : Fin 41) : ℚ := ((dT k).getD v 0 : ℚ)
/-- The factors over the integers. -/
noncomputable def sF (k : Fin 3) : ℤ[X] := toPoly (fT k)

theorem sA_symm : sAᵀ = sA := qmat_transpose _ sym_A

theorem sE_symm (k : Fin 3) : (sE k)ᵀ = sE k := by
  rw [sE, transpose_smul, qmat_transpose _ (sym_E k)]

theorem sR_symm : sRᵀ = sR := by rw [sR, transpose_smul, qmat_transpose _ sym_R]

theorem sR_sq : sR * sR = 1 := by
  ext i j
  rw [sR, smul_mul_smul_comm, Matrix.smul_apply, qmat_mul _ _ len_R sym_R, R_sq, Matrix.one_apply]
  split_ifs <;> norm_num

theorem sA_conj : sRᵀ * sA * sR = sB := by
  have h : sA * sR = sR * sB := by
    ext i j
    rw [sR, sA, sB, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, Matrix.smul_apply,
      qmat_mul _ _ len_A sym_R, qmat_mul _ _ len_R sym_B, AR_RB]
  rw [sR_symm, mul_assoc, h, ← mul_assoc, sR_sq, one_mul]

theorem sE_comm (k : Fin 3) : Commute (sE k) sA := by
  change sE k * sA = sA * sE k
  ext i j
  rw [sE, sA, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, Matrix.smul_apply,
    qmat_mul _ _ (len_E k) sym_A, qmat_mul _ _ len_A (sym_E k), EA_AE]

theorem sE_sum : sE 0 + sE 1 + sE 2 = 1 := by
  ext i j
  have h : (ent Data.E1 i j + ent Data.E2 i j + ent Data.E3 i j : ℚ) = if i = j then 40 else 0 := by
    exact_mod_cast sum_E i j
  change (1 / 40 : ℚ) * (ent Data.E1 i j : ℚ) + (1 / 40 : ℚ) * (ent Data.E2 i j : ℚ)
    + (1 / 40 : ℚ) * (ent Data.E3 i j : ℚ) = _
  rw [Matrix.one_apply]
  split_ifs at h ⊢ <;> linarith

theorem sR_split : sR = sE 0 * diagonal (sD 0) + sE 1 * diagonal (sD 1) + sE 2 * diagonal (sD 2) := by
  ext i j
  have h : (10 * ent Data.R4 i j : ℚ) = ent Data.E1 i j * (dT 0).getD j 0
      + ent Data.E2 i j * (dT 1).getD j 0 + ent Data.E3 i j * (dT 2).getD j 0 := by
    exact_mod_cast R_split i j
  rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal, mul_diagonal, mul_diagonal]
  change (1 / 4 : ℚ) * (ent Data.R4 i j : ℚ) = (1 / 40 : ℚ) * (ent Data.E1 i j : ℚ) * _
    + (1 / 40 : ℚ) * (ent Data.E2 i j : ℚ) * _ + (1 / 40 : ℚ) * (ent Data.E3 i j : ℚ) * _
  simp only [sD]
  linarith

theorem sR_one : sR *ᵥ (1 : Fin 41 → ℚ) = 1 := by
  rw [← qv_ones, sR, smul_mulVec, ← qv_tv _ len_R]
  funext i
  rw [Pi.smul_apply, qv, getD_tv, R_ones, qv_ones]
  norm_num

/-- The integer walk vectors. -/
def iw (k : ℕ) : Fin 41 → ℤ := (mat Data.A ^ k) *ᵥ 1

theorem iw_mod (k : ℕ) (hk : k < 41) (i : Fin 41) :
    ((iw k i : ℤ) : ZMod 11) = ((ent Data.W k i : ℤ) : ZMod 11) := by
  induction k generalizing i with
  | zero => rw [walk_zero i]; simp [iw]
  | succ k ih =>
    have h1 : iw (k + 1) = mat Data.A *ᵥ iw k := by
      rw [iw, iw, pow_succ', mulVec_mulVec]
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (walk_succ ⟨k, by omega⟩ i)
    rw [Int.cast_sub, sub_eq_zero] at h2
    rw [show ent Data.W (k + 1) i = ent Data.W ((⟨k, by omega⟩ : Fin 40) + 1) i from rfl, h2, h1,
      dot_eq 41 _ _ (len_A i), mulVec, dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [ih (by omega) l]; rfl

theorem sA_cyclic : Cyclic sA := by
  let M : Matrix (Fin 41) (Fin 41) ℤ := fun k i => iw k i
  let N : Matrix (Fin 41) (Fin 41) ℤ := fun i l => ent Data.V l i
  have h1 : (M * N).map (Int.castRingHom (ZMod 11)) = 1 := by
    ext k l
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (walk_inv k l)
    rw [Int.cast_sub, sub_eq_zero, dot_eq 41 _ _ (len_W k)] at h2
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.one_apply]
    push_cast at h2 ⊢
    rw [← h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    change ((iw k i : ℤ) : ZMod 11) * _ = _
    rw [iw_mod k k.2 i]; rfl
  have h3 : M.det ≠ 0 := by
    intro h0
    have h4 := congrArg Matrix.det h1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, h0, zero_mul, map_zero, det_one] at h4
    exact absurd h4 (by decide)
  let Q : Matrix (Fin 41) (Fin 41) ℚ := M.map (Int.castRingHom ℚ)
  have h5 : IsUnit Q.det := by
    have : Q.det = (M.det : ℚ) := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = _
      rw [← RingHom.map_det]; rfl
    rw [this, isUnit_iff_ne_zero]; exact_mod_cast h3
  have h6 : ∀ k : Fin 41, Q k = (sA ^ (k : ℕ)) *ᵥ (1 : Fin 41 → ℚ) := by
    intro k
    have h7 : sA = (Int.castRingHom ℚ).mapMatrix (mat Data.A) := rfl
    rw [h7, ← map_pow]
    funext i
    change (Int.castRingHom ℚ) (((mat Data.A) ^ (k : ℕ) *ᵥ 1) i) = _
    simp [mulVec, dotProduct]
  rw [Cyclic, eq_top_iff]
  intro x _
  have h8 : x = (x ᵥ* Q⁻¹) ᵥ* Q := by rw [vecMul_vecMul, nonsing_inv_mul _ h5, vecMul_one]
  have h9 : (x ᵥ* Q⁻¹) ᵥ* Q = ∑ k : Fin 41, (x ᵥ* Q⁻¹) k • Q k := by
    funext i; simp [vecMul, dotProduct]
  rw [h8, h9]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_⟩)
  exact (h6 k).symm

theorem sE_kill (k : Fin 3) : aeval sA ((sF k).map (Int.castRingHom ℚ)) * sE k = 0 := by
  apply sA_cyclic.eq_zero
  · exact ((commute_aeval (Commute.refl sA) _)).mul_left (sE_comm k)
  · have h1 := qv_hv Data.A len_A (tv (eT k) ones) (fT k)
    rw [qv_eq_zero (kill_ok k), qv_tv _ (len_E k), qv_ones] at h1
    rw [← mulVec_mulVec, sE, smul_mulVec, mulVec_smul]
    change (1 / 40 : ℚ) • (aeval (qmat Data.A) _ *ᵥ _) = 0
    rw [sF, ← h1, smul_zero]

theorem sF_monic (k : Fin 3) : (sF k).Monic := (toPoly_monic _ (last_ok k)).1

theorem coeff_toPoly_zero : ∀ l : List ℤ, (toPoly l).coeff 0 = l.getD 0 0
  | [] => by simp [toPoly]
  | a :: l => by simp [toPoly]

theorem sA_unit : IsUnit sA := by
  have h0 := aeval_prod (A := sA) (F := fun k => (sF k).map (Int.castRingHom ℚ)) sE_sum sE_kill
  set q := (sF 0).map (Int.castRingHom ℚ) * (sF 1).map (Int.castRingHom ℚ)
    * (sF 2).map (Int.castRingHom ℚ) with hq
  have hc : q.coeff 0 ≠ 0 := by
    have : ∀ k, ((sF k).map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
      intro k
      rw [coeff_map, sF, coeff_toPoly_zero]
      have := const_ok k
      simpa using this
    rw [hq, mul_coeff_zero, mul_coeff_zero]
    exact mul_ne_zero (mul_ne_zero (this 0) (this 1)) (this 2)
  have h1 : sA * aeval sA q.divX = -(q.coeff 0 • 1) := by
    have e := congrArg (aeval sA) (X_mul_divX_add q)
    rw [map_add, map_mul, aeval_X, aeval_C, h0, Algebra.algebraMap_eq_smul_one] at e
    exact eq_neg_of_add_eq_zero_left e
  refine IsUnit.of_mul_eq_one (-(q.coeff 0)⁻¹ • aeval sA q.divX) ?_
  rw [mul_smul_comm, h1, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem ob_spec {k : Fin 3} {i j : Fin 41} (h : ob (eT k) i j = true) :
    ¬ (sE k i j = 0 ∧ ((sA - 2 • (sA * sE k)) i j = 0 ∨ (sA - 2 • (sA * sE k)) i j = 1 ∨
        (sA - 2 • (sA * sE k)) i j = -1)) := by
  rw [sub_two_apply]
  have h1 : (sA * sE k) i j = (1 / 40 : ℚ) * (dot (rw' Data.A i) (rw' (eT k) j) : ℚ) := by
    rw [sE, mul_smul_comm, Matrix.smul_apply, sA, qmat_mul _ _ len_A (sym_E k)]; rfl
  have h2 : sE k i j = (1 / 40 : ℚ) * (ent (eT k) i j : ℚ) := rfl
  have h3 : sA i j = (ent Data.A i j : ℚ) := rfl
  rw [h1, h2, h3]
  rintro ⟨a, b⟩
  have a' : ent (eT k) i j = 0 := by
    have : (ent (eT k) i j : ℚ) = 0 := by linarith
    exact_mod_cast this
  have b' : 40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' (eT k) j) = 0 ∨
      40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' (eT k) j) = 40 ∨
      40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' (eT k) j) = -40 := by
    rcases b with b | b | b
    · left
      have : (40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' (eT k) j) : ℚ) = 0 := by linarith
      exact_mod_cast this
    · right; left
      have : (40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' (eT k) j) : ℚ) = 40 := by linarith
      exact_mod_cast this
    · right; right
      have : (40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' (eT k) j) : ℚ) = -40 := by linarith
      exact_mod_cast this
  simp only [ob, a', Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    not_true_eq_false, false_or, Bool.or_eq_false_iff] at h
  exact b'.elim h.1.1 fun b => b.elim h.1.2 h.2

theorem sE_obstructed (k : Fin 3) : Obstructed sA (sE k) := by
  have hii : ∀ i, sE k i i = (1 / 40 : ℚ) * (ent (eT k) i i : ℚ) := fun _ => rfl
  constructor
  · intro i h
    rw [hii] at h
    apply half_ok k i
    have : (2 * ent (eT k) i i : ℚ) = 40 := by linarith
    exact_mod_cast this
  · intro W hW
    have step : ∀ i : Fin 41, ∀ hj : (pT k).getD i 0 < 41, (W i ↔ W ⟨(pT k).getD i 0, hj⟩) := by
      intro i hj
      rcases (tree_ok k i).2.1 with h | h
      · have : (⟨(pT k).getD i 0, hj⟩ : Fin 41) = i := Fin.ext h
        rw [this]
      · by_contra hn
        exact ob_spec (j := ⟨(pT k).getD i 0, hj⟩) h (hW _ _ hn)
    have root : ∀ i, Fractional (sE k) i → (W i ↔ W 0) := by
      intro i hi
      have h1 := (tree_ok k i).1
      have h2 := (tree_ok k ⟨_, h1⟩).1
      have h3 : (pT k).getD ((pT k).getD i 0) 0 = 0 := by
        rcases (tree_ok k i).2.2 with h | h | h
        · exact absurd (by rw [hii, h]; simp) hi.1
        · exact absurd (by rw [hii, h]; norm_num) hi.2
        · exact h
      have h4 : (⟨_, h2⟩ : Fin 41) = 0 := Fin.ext h3
      rw [step i h1, step _ h2, h4]
    intro i j hi hj
    exact (root i hi).trans (root j hj).symm

theorem seed_split : Split sA sR (fun k => (sF k).map (Int.castRingHom ℚ)) sE sD where
  symm := sA_symm
  det := sA_unit
  cyclic := sA_cyclic
  monic k := (sF_monic k).map _
  degree := by
    have hn : ∀ k, ((sF k).map (Int.castRingHom ℚ)).natDegree = (sF k).natDegree := fun k =>
      (sF_monic k).natDegree_map _
    simp only [hn]
    simp only [sF]
    have h := fun k => (toPoly_monic _ (last_ok k)).2
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have := length_ok
    rw [Fintype.card_fin]
    omega
  Esymm := sE_symm
  comm := sE_comm
  sum := sE_sum
  kill := sE_kill
  sign k v := by
    rcases sign_D k v with h | h
    · left; simp only [sD, h]; simp
    · right; simp only [sD, h]; simp
  R_eq := sR_split
  R_orth := by rw [sR_symm, sR_sq]
  R_one := sR_one
  R_ne := by
    have h : sR 0 0 = 3 / 4 := by
      change (1 / 4 : ℚ) * (ent Data.R4 0 0 : ℚ) = _
      rw [R_entry]; norm_num
    exact ⟨0, 0, by rw [h]; norm_num, by rw [h]; norm_num⟩
  obs := sE_obstructed

end LinkedSwitching
