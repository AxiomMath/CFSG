module
public import Init.Data.Bool
public import Init.PropLemmas


/-!
# Supplementary lemmas for `Init.Data.Bool`

Lemmas about notions from `Init.Data.Bool` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem beq_toNat_one (b : Bool) : Nat.beq b.toNat 1 = b := by cases b <;> rfl

theorem nbeq_bool (a b : Bool) : Nat.beq a.toNat b.toNat = (a == b) := by
  cases a <;> cases b <;> rfl

theorem step_xor (c1 c2 : Bool) (x y m : Nat) :
    (if (c1 ^^ c2) = true then x ^^^ y ^^^ m else x ^^^ y) =
      (if c1 = true then x ^^^ m else x) ^^^ (if c2 = true then y ^^^ m else y) := by
  cases c1 <;> cases c2
  · rfl
  · exact Nat.xor_assoc x y m
  · change x ^^^ y ^^^ m = x ^^^ m ^^^ y
    rw [Nat.xor_assoc, Nat.xor_comm y m, ← Nat.xor_assoc]
  · change x ^^^ y = x ^^^ m ^^^ (y ^^^ m)
    rw [Nat.xor_assoc, Nat.xor_comm m (y ^^^ m), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem testBit_nxor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

section

theorem bxor_pair (A B a b : Bool) : ((A ^^ B) ^^ (a ^^ b)) = ((A ^^ a) ^^ (B ^^ b)) := by
  cases A <;> cases B <;> cases a <;> cases b <;> rfl

theorem xor_eq_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  revert a b; decide

end

end CFSG
