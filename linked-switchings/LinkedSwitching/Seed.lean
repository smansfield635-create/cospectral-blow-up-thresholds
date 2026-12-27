module

public import LinkedSwitching.Corona
public import LinkedSwitching.ListCalc
public import LinkedSwitching.Data
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # The seed graph on 41 vertices satisfies the invariant -/

namespace LinkedSwitching

open Matrix Polynomial

/-- The integer matrix with the listed rows. -/
def mat (L : List (List ℤ)) : Matrix (Fin 41) (Fin 41) ℤ := fun i j => ent L i j

/-- The rational matrix with the listed rows. -/
def qmat (L : List (List ℤ)) : Matrix (Fin 41) (Fin 41) ℚ := (mat L).map (Int.cast : ℤ → ℚ)

/-- Row `i` of a table. -/
def rw' (L : List (List ℤ)) (i : ℕ) : List ℤ := L.getD i []

theorem sym_A : ∀ i j : Fin 41, ent Data.A i j = ent Data.A j i := by decide +kernel
theorem sym_B : ∀ i j : Fin 41, ent Data.B i j = ent Data.B j i := by decide +kernel
theorem sym_R : ∀ i j : Fin 41, ent Data.R4 i j = ent Data.R4 j i := by decide +kernel

/-- The three projection tables. -/
def eT : Fin 3 → List (List ℤ) := ![Data.E1, Data.E2, Data.E3]
/-- The three factors. -/
def fT : Fin 3 → List ℤ := ![Data.f1, Data.f2, Data.f3]
/-- The three parent tables. -/
def pT : Fin 3 → List ℕ := ![Data.par1, Data.par2, Data.par3]
/-- The three sign tables. -/
def dT : Fin 3 → List ℤ := ![Data.D1, Data.D2, List.replicate 41 1]

theorem sym_E : ∀ k : Fin 3, ∀ i j : Fin 41, ent (eT k) i j = ent (eT k) j i := by decide +kernel

/-- A table has 41 rows of length at most 41. -/
theorem len_A : ∀ i : Fin 41, (rw' Data.A i).length ≤ 41 := by decide +kernel
theorem len_R : ∀ i : Fin 41, (rw' Data.R4 i).length ≤ 41 := by decide +kernel
theorem len_E : ∀ k : Fin 3, ∀ i : Fin 41, (rw' (eT k) i).length ≤ 41 := by decide +kernel
theorem len_W : ∀ i : Fin 41, (rw' Data.W i).length ≤ 41 := by decide +kernel

/-- Products of tables, when the second one is symmetric. -/
theorem mat_mul (L M : List (List ℤ)) (hL : ∀ i : Fin 41, (rw' L i).length ≤ 41)
    (hM : ∀ i j : Fin 41, ent M i j = ent M j i) (i j : Fin 41) :
    (mat L * mat M) i j = dot (rw' L i) (rw' M j) := by
  rw [Matrix.mul_apply, dot_eq 41 _ _ (hL i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ent L i l * ent M l j = _
  rw [hM l j]; rfl

theorem R_sq : ∀ i j : Fin 41, dot (rw' Data.R4 i) (rw' Data.R4 j) = if i = j then 16 else 0 := by
  decide +kernel

theorem AR_RB : ∀ i j : Fin 41,
    dot (rw' Data.A i) (rw' Data.R4 j) = dot (rw' Data.R4 i) (rw' Data.B j) := by
  decide +kernel

theorem EA_AE : ∀ k : Fin 3, ∀ i j : Fin 41,
    dot (rw' (eT k) i) (rw' Data.A j) = dot (rw' Data.A i) (rw' (eT k) j) := by
  decide +kernel

theorem sum_E : ∀ i j : Fin 41, ent Data.E1 i j + ent Data.E2 i j + ent Data.E3 i j
    = if i = j then 40 else 0 := by decide +kernel

theorem R_split : ∀ i j : Fin 41, 10 * ent Data.R4 i j =
    ent Data.E1 i j * (dT 0).getD j 0 + ent Data.E2 i j * (dT 1).getD j 0
      + ent Data.E3 i j * (dT 2).getD j 0 := by decide +kernel

theorem sign_D : ∀ k : Fin 3, ∀ j : Fin 41, (dT k).getD j 0 = 1 ∨ (dT k).getD j 0 = -1 := by
  decide +kernel

/-- The all-ones list. -/
def ones : List ℤ := List.replicate 41 1

theorem R_ones : ∀ i : Fin 41, dot (rw' Data.R4 i) ones = 4 := by decide +kernel

/-- Table times list. -/
def tv (L : List (List ℤ)) (v : List ℤ) : List ℤ := L.map fun r => dot r v

/-- Horner evaluation of a polynomial in a table, applied to a list. -/
def hv (L : List (List ℤ)) (w : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => padd (w.map (c * ·)) (tv L (hv L w l))

theorem kill_ok : ∀ k : Fin 3, zeroMod 0 (hv Data.A (tv (eT k) ones) (fT k)) = true := by
  decide +kernel

theorem const_ok : ∀ k : Fin 3, (fT k).getD 0 0 ≠ 0 := by decide +kernel
theorem last_ok : ∀ k : Fin 3, (fT k).getLast? = some 1 := by decide +kernel
theorem length_ok : (fT 0).length + (fT 1).length + (fT 2).length = 44 := by decide +kernel

theorem walk_zero : ∀ i : Fin 41, ((ent Data.W 0 i : ℤ) : ZMod 11) = 1 := by decide +kernel
theorem walk_succ : ∀ k : Fin 40, ∀ i : Fin 41,
    (11 : ℤ) ∣ ent Data.W (k + 1) i - dot (rw' Data.A i) (rw' Data.W k) := by decide +kernel
theorem walk_inv : ∀ k l : Fin 41,
    (11 : ℤ) ∣ dot (rw' Data.W k) (rw' Data.V l) - if k = l then 1 else 0 := by decide +kernel

theorem half_ok : ∀ k : Fin 3, ∀ i : Fin 41, 2 * ent (eT k) i i ≠ 40 := by decide +kernel

/-- A pair that cannot lie on the boundary of a switching class. -/
def ob (E : List (List ℤ)) (i j : ℕ) : Bool :=
  !(ent E i j == 0) || !(let x := 40 * ent Data.A i j - 2 * dot (rw' Data.A i) (rw' E j)
    x == 0 || x == 40 || x == -40)

theorem tree_ok : ∀ k : Fin 3, ∀ i : Fin 41,
    (pT k).getD i 0 < 41 ∧ ((pT k).getD i 0 = i ∨ ob (eT k) i ((pT k).getD i 0) = true) ∧
    (ent (eT k) i i = 0 ∨ ent (eT k) i i = 40 ∨ (pT k).getD ((pT k).getD i 0) 0 = 0) := by
  decide +kernel

theorem R_entry : ent Data.R4 0 0 = 3 := by decide +kernel
theorem A_entries : ∀ i j : Fin 41, (ent Data.A i j = 0 ∨ ent Data.A i j = 1) ∧
    ent Data.A i i = 0 := by decide +kernel
theorem B_entries : ∀ i j : Fin 41, (ent Data.B i j = 0 ∨ ent Data.B i j = 1) ∧
    ent Data.B i i = 0 := by decide +kernel

end LinkedSwitching
