module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coxeter.Matrix`

Lemmas about notions from `Mathlib.GroupTheory.Coxeter.Matrix` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem pws_reindex_refl {ι : Type} (M : CoxeterMatrix ι) :
    M.reindex (Equiv.refl ι) = M :=
  CoxeterMatrix.ext (Matrix.ext fun _ _ => rfl)

section

theorem B_eq_two_iff_A_eq_two (n : ℕ) (i j : Fin n) :
    CoxeterMatrix.B n i j = 2 ↔ CoxeterMatrix.A n i j = 2 := by
  simp only [CoxeterMatrix.A, CoxeterMatrix.B, Matrix.of_apply]
  split_ifs <;> omega

theorem coxeterMatrixE₆_diag : ∀ i : Fin 6, CoxeterMatrix.E₆ i i = 1 := by decide +kernel

lemma ggBCDE_reindex_refl {ι : Type*} (M : CoxeterMatrix ι) :
    M.reindex (Equiv.refl ι) = M :=
  CoxeterMatrix.ext (Matrix.ext fun _ _ => rfl)

lemma ggCoxeterMatrixA_M_le_three (m : ℕ) (i j : Fin m) (_hij : i ≠ j) :
    (CoxeterMatrix.A m).M i j ≤ 3 := by
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  split_ifs <;> omega

lemma ggHLT_coxeter_reindex_refl {ι : Type} (M : CoxeterMatrix ι) :
    M = M.reindex (Equiv.refl ι) := by
  apply CoxeterMatrix.ext
  ext i j
  rw [CoxeterMatrix.reindex_apply]
  simp

lemma ggQ2_A_label (n : ℕ) (u v : Fin n) :
    CoxeterMatrix.A n u v =
      if u = v then 1 else if ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)) then 3 else 2 := by
  show (if u = v then 1 else if (v.val + 1 = u.val ∨ u.val + 1 = v.val) then 3 else 2) =
       (if u = v then 1 else if (u.val + 1 = v.val ∨ v.val + 1 = u.val) then 3 else 2)
  by_cases huv : u = v
  · rw [ite_eq_left huv, ite_eq_left huv]
  · rw [ite_eq_right huv, ite_eq_right huv]
    by_cases h : (v.val + 1 = u.val ∨ u.val + 1 = v.val)
    · rw [ite_eq_left h, ite_eq_left (h.elim Or.inr Or.inl)]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (hh.elim Or.inr Or.inl))]

lemma ggQ2_reindex_trans {Γ Γ' Γ'' : Type*} (M : CoxeterMatrix Γ) (e : Γ ≃ Γ')
    (e' : Γ' ≃ Γ'') : (M.reindex e).reindex e' = M.reindex (e.trans e') := by
  ext a b
  simp [CoxeterMatrix.reindex_apply, Equiv.trans_apply]

theorem ggQ2mcr_A_ne_six (n : ℕ) (i j : Fin n) : CoxeterMatrix.A n i j ≠ 6 := by
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  split_ifs <;> omega

theorem ggQ2mcr_E6_ne_six (u v : Fin 6) : CoxeterMatrix.E₆ u v ≠ 6 := by
  fin_cases u <;> fin_cases v <;> decide

theorem ggQ2mcr_E7_ne_six (u v : Fin 7) : CoxeterMatrix.E₇ u v ≠ 6 := by
  fin_cases u <;> fin_cases v <;> decide

theorem ggQ2mcr_E8_ne_six (u v : Fin 8) : CoxeterMatrix.E₈ u v ≠ 6 := by
  fin_cases u <;> fin_cases v <;> decide

lemma ggQ2x_B_apply (n : ℕ) (i j : Fin n) :
    (CoxeterMatrix.B n) i j =
      if i = j then 1
      else if (i.val = n - 1 ∧ j.val = n - 2) ∨ (j.val = n - 1 ∧ i.val = n - 2) then 4
      else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3
      else 2 := rfl

theorem ggQ2x_Bn_ne_six (n : ℕ) (i j : Fin n) : CoxeterMatrix.B n i j ≠ 6 := by
  simp only [CoxeterMatrix.B, Matrix.of_apply]
  split_ifs <;> omega

theorem l05nBL_reindex_trans {ι κ ν : Type} (M : CoxeterMatrix ι) (e : ι ≃ κ)
    (f : κ ≃ ν) : (M.reindex e).reindex f = M.reindex (e.trans f) := by
  apply CoxeterMatrix.ext
  funext x y
  simp only [CoxeterMatrix.reindex_apply, Equiv.symm_trans_apply]

lemma l05nDP1_B_apply (n : ℕ) (u v : Fin n) :
    CoxeterMatrix.B n u v =
      if u = v then 1
      else if ((u = n - 1 ∧ v = n - 2) ∨ (v = n - 1 ∧ u = n - 2)) then 4
      else if ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)) then 3 else 2 := by
  show (if u = v then 1
      else if (u = n - 1 ∧ v = n - 2 ∨ v = n - 1 ∧ u = n - 2) then 4
      else if (v.val + 1 = u.val ∨ u.val + 1 = v.val) then 3 else 2) =
    (if u = v then 1
      else if ((u = n - 1 ∧ v = n - 2) ∨ (v = n - 1 ∧ u = n - 2)) then 4
      else if (u.val + 1 = v.val ∨ v.val + 1 = u.val) then 3 else 2)
  by_cases huv : u = v
  · rw [ite_eq_left huv, ite_eq_left huv]
  · rw [ite_eq_right huv, ite_eq_right huv]
    by_cases h4 : (u = n - 1 ∧ v = n - 2 ∨ v = n - 1 ∧ u = n - 2)
    · rw [ite_eq_left h4, ite_eq_left h4]
    · rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h : (v.val + 1 = u.val ∨ u.val + 1 = v.val)
      · rw [ite_eq_left h, ite_eq_left (h.elim Or.inr Or.inl)]
      · rw [ite_eq_right h, ite_eq_right (fun hh => h (hh.elim Or.inr Or.inl))]

theorem le_three_E6 (i j : Fin 6) (hij : i ≠ j) :
    (CoxeterMatrix.E₆).M i j ≤ 3 := by
  fin_cases i <;> fin_cases j <;> decide

theorem le_three_E7 (i j : Fin 7) (hij : i ≠ j) :
    (CoxeterMatrix.E₇).M i j ≤ 3 := by
  fin_cases i <;> fin_cases j <;> decide

theorem le_three_E8 (i j : Fin 8) (hij : i ≠ j) :
    (CoxeterMatrix.E₈).M i j ≤ 3 := by
  fin_cases i <;> fin_cases j <;> decide

theorem pjg_coxA_entry (m : ℕ) (i j : Fin m) :
    (CoxeterMatrix.A m) i j =
      if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 :=
  rfl

lemma pk1_E7_ne (i j : Fin 7) :
    CoxeterMatrix.E₇ i j ≠ 4 ∧ CoxeterMatrix.E₇ i j ≠ 6 := by
  fin_cases i <;> fin_cases j <;> decide

theorem pks_F4_no6 (i j : Fin 4) : (CoxeterMatrix.F₄) i j ≠ 6 := by
  fin_cases i <;> fin_cases j <;> decide

lemma tbT_A_apply {m : ℕ} (i j : Fin m) :
    (CoxeterMatrix.A m) i j =
      if i = j then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3 else 2 := by
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  by_cases h : i = j
  · simp [h]
  · by_cases ha : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp [h, ha, or_comm]
    · simp [h, ha]
      tauto

theorem zg_labels6 :
    ∀ i j : Fin 6, i ≠ j → CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₆]

theorem zg_labels7 :
    ∀ i j : Fin 7, i ≠ j → CoxeterMatrix.E₇ i j = 2 ∨ CoxeterMatrix.E₇ i j = 3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₇]

theorem zg_labels8 :
    ∀ i j : Fin 8, i ≠ j → CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₈]

end

end CFSG
