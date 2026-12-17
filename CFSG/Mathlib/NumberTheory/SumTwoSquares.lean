module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.SumTwoSquares`

Lemmas about notions from `Mathlib.NumberTheory.SumTwoSquares` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Matrix
variable {r : ℕ}

theorem qsPSU_exp_pos (hp : r.Prime) {q : ℕ} (hq2 : 2 ≤ q) (hpq : ¬ r ∣ q) :
    1 ≤ padicValInt r ((-(q : ℤ)) ^ orderOf (-(q : ZMod r)) - 1) := by
  have : Fact r.Prime := ⟨hp⟩
  have hne0 : (-(q : ZMod r)) ≠ 0 :=
    neg_ne_zero.2 (fun h => hpq ((ZMod.natCast_eq_zero_iff q r).1 h))
  have hepos : 0 < orderOf (-(q : ZMod r)) := by
    rw [orderOf_pos_iff]
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨r - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one hne0⟩
  have hdvd : (r : ℤ) ∣ (-(q : ℤ)) ^ orderOf (-(q : ZMod r)) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx : (-(q : ZMod r)) ^ orderOf (-(q : ZMod r)) = 1 := pow_orderOf_eq_one _
    push_cast
    exact sub_eq_zero.2 hx
  have hne : (-(q : ℤ)) ^ orderOf (-(q : ZMod r)) - 1 ≠ 0 := by
    intro h
    have h1 : (-(q : ℤ)) ^ orderOf (-(q : ZMod r)) = 1 := sub_eq_zero.1 h
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one] at h2
    have h3 : q = 1 := (Nat.pow_eq_one.1 h2).resolve_right (by omega)
    omega
  rcases (padicValInt_dvd_iff 1 ((-(q : ℤ)) ^ orderOf (-(q : ZMod r)) - 1)).1
      (by simpa using hdvd) with h | h
  · exact absurd h hne
  · exact h

end

end CFSG
