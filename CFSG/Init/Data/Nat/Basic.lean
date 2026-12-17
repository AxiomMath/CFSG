module
public import Init.Core
public import Init.Data.Nat.Basic


/-!
# Supplementary lemmas for `Init.Data.Nat.Basic`

Lemmas about notions from `Init.Data.Nat.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

theorem blt_eq_true {a b : Nat} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr fun h' => h (Nat.blt_eq.mp h')

theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.blt_eq.mpr h

theorem decLtN (a b : Nat) : decide (a < b) = Nat.blt a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.blt_eq ▸ h

theorem nIf_blt (y x t e : Nat) :
    Bool.rec (motive := fun _ => Nat) e t (Nat.blt y x) = if y < x then t else e := by
  by_cases h : y < x
  · rw [Nat.blt_eq.mpr h, ite_eq_left h]
  · have hb : Nat.blt y x = false := by
      cases h' : Nat.blt y x
      · rfl
      · exact absurd (Nat.blt_eq.mp h') h
    rw [hb, ite_eq_right h]

theorem repeat_succ' {α : Type} (f : α → α) (m : Nat) (a : α) :
    Nat.repeat f (m + 1) a = f (Nat.repeat f m a) := rfl

theorem repeat_zero' {α : Type} (f : α → α) (a : α) : Nat.repeat f 0 a = a := rfl

section

theorem bIf_lt {a b : Nat} {X : Bool} (h : Bool.rec (motive := fun _ => Bool) true X (Nat.blt a b) = true) :
    a < b → X = true := fun hab => by
  rw [Nat.blt_eq.mpr hab] at h
  exact h

end

end CFSG
