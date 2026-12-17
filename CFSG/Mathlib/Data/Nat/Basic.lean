module

public import Mathlib.Data.Nat.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Basic`

Lemmas about notions from `Mathlib.Data.Nat.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem testBit_foldl (l : List Nat) (a q : Nat) :
    (l.foldl (fun acc p => acc ||| (1 <<< p)) a).testBit q = (a.testBit q || decide (q ∈ l)) := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : q = p
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem testBit_ofBits_aux (f : Nat → Bool) (i : Nat) (L : List Nat) (acc : Nat) :
    (L.foldl (fun acc j => if f j then acc ||| (1 <<< j) else acc) acc).testBit i =
      (acc.testBit i || (decide (i ∈ L) && f i)) := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih]
    by_cases hi : a = i
    · subst hi
      by_cases h : f a = true <;> simp [h, Nat.testBit_or, Nat.one_shiftLeft]
    · by_cases h : f a = true <;>
        simp [h, hi, Ne.symm hi, Nat.testBit_or, Nat.one_shiftLeft]

end CFSG
