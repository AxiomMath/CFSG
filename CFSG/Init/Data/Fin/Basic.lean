module
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.PropLemmas


/-!
# Supplementary lemmas for `Init.Data.Fin.Basic`

Lemmas about notions from `Init.Data.Fin.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem cases_j : ∀ j : Fin 8, ∀ i : Fin 2, j ≠ 3 → j ≠ 4 → j ≠ 0 → (j = 6 ∧ i = 0) ∨
    ((j = 1 ∧ i = 0) ∨ (j = 1 ∧ i = 1) ∨ (j = 2 ∧ i = 0) ∨ (j = 2 ∧ i = 1) ∨
      (j = 7 ∧ i = 0) ∨ (j = 7 ∧ i = 1) ∨ (j = 5 ∧ i = 0) ∨ (j = 5 ∧ i = 1) ∨
      (j = 6 ∧ i = 1)) := by
  decide

theorem castSucc_ne_three : ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4) := by
  decide

theorem fin3_add1_ne (i : Fin 3) : i + 1 ≠ i := by
  revert i
  decide

theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem fin3_ne_zero : ∀ a : Fin 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide

theorem fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem fin4_one_ne_zero : (1 : Fin 4) ≠ 0 := by decide

theorem fin4_rev0 : Fin.rev (0 : Fin 4) = 3 := rfl

theorem fin4_rev1 : Fin.rev (1 : Fin 4) = 2 := rfl

theorem fin4_rev2 : Fin.rev (2 : Fin 4) = 1 := rfl

theorem fin4_rev3 : Fin.rev (3 : Fin 4) = 0 := rfl

theorem fin4_three_ne_two : (3 : Fin 4) ≠ 2 := by decide

theorem fin4_two_ne_three : (2 : Fin 4) ≠ 3 := by decide

theorem fin4_zero_ne_one : (0 : Fin 4) ≠ 1 := by decide

theorem fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem fin5_rev0 : Fin.rev (0 : Fin 5) = 4 := rfl

theorem fin5_rev1 : Fin.rev (1 : Fin 5) = 3 := rfl

theorem fin5_rev2 : Fin.rev (2 : Fin 5) = 2 := rfl

theorem fin5_rev3 : Fin.rev (3 : Fin 5) = 1 := rfl

theorem fin5_rev4 : Fin.rev (4 : Fin 5) = 0 := rfl

theorem fin8_eq_of_xor_eq_zero : ∀ x y : Fin 8, x ^^^ y = 0 → x = y := by
  decide

theorem fin8_xor_self : ∀ k : Fin 8, k ^^^ k = 0 := by
  decide

theorem fin8_xor_val (a b : Fin 8) : (a ^^^ b).val = a.val ^^^ b.val := by
  rw [Fin.xor_val, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt)]

theorem fin8_xor_zero : ∀ k : Fin 8, k ^^^ 0 = k := by
  decide

theorem fin_three_add_two_ne (i : Fin 3) : i + 2 ≠ i := by revert i; decide

theorem fin_three_eq_or (i t : Fin 3) : t = i ∨ t = i + 1 ∨ t = i + 2 := by
  revert i t
  decide

theorem fin_three_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide

theorem fin_three_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide

theorem one_ne_two_three : (1 : Fin 3) ≠ 2 := by decide

theorem one_sub_ne (e : Fin 2) : 1 - e ≠ e := by
  revert e
  decide

theorem rev_ne_self_six : ∀ k : Fin 6, Fin.rev k ≠ k := by decide

theorem xor_xor_self (a b : Fin 8) : a ^^^ b ^^^ b = a := by
  revert a b
  decide

section

theorem e6rc_ne_24 : (2 : Fin 6) ≠ 4 := by decide

theorem fin2_rev0 : Fin.rev (0 : Fin 2) = 1 := rfl

theorem fin4_eq :  ∀ i j : Fin 4, ((i = 1 ∨ i = 2) ↔ (j = 1 ∨ j = 2)) →
    ((i = 1 ∨ i = 3) ↔ (j = 1 ∨ j = 3)) → i = j  := by
  decide +kernel

theorem fin8_zero_xor : ∀ k : Fin 8, 0 ^^^ k = k := by
  decide

theorem zsna_one_ne_two : (1 : Fin 4) ≠ 2 := by decide

theorem zsna_three_ne_one : (3 : Fin 4) ≠ 1 := by decide

theorem zsna_three_ne_zero : (3 : Fin 4) ≠ 0 := by decide

theorem zsna_two_ne_zero : (2 : Fin 4) ≠ 0 := by decide

theorem zsna_zero_ne_three : (0 : Fin 4) ≠ 3 := by decide

theorem zsna_zero_ne_two : (0 : Fin 4) ≠ 2 := by decide

end

end CFSG
