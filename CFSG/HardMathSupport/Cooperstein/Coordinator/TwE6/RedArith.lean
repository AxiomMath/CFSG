module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF

set_option linter.unusedSectionVars false

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.TwE6

theorem win_inner {f δ g r m : ℕ} (hg : g ∣ δ) (hδ : 1 ≤ δ) (hr : g * r = 2 * f)
    (hm : 39 * r ≤ m) : 78 * f ≤ δ * m := by
  have hgδ : g ≤ δ := Nat.le_of_dvd hδ hg
  calc 78 * f = g * (39 * r) := by nlinarith
    _ ≤ δ * m := Nat.mul_le_mul hgδ hm

theorem win_outer {f δ g r m : ℕ} (hg : g ∣ δ) (hδ : 1 ≤ δ) (hg1 : 1 ≤ g) (hr : g * r = 2 * f)
    (hm : 39 * r + 1 ≤ m) : 78 * f + 1 ≤ δ * m := by
  have hgδ : g ≤ δ := Nat.le_of_dvd hδ hg
  calc 78 * f + 1 ≤ g * (39 * r + 1) := by nlinarith
    _ ≤ δ * m := Nat.mul_le_mul hgδ hm

theorem win_outer_79 {f δ m : ℕ} (hg : f ∣ δ) (hδ : 1 ≤ δ) (hf : 1 ≤ f) (hm : 79 ≤ m) :
    78 * f + 1 ≤ δ * m := by
  have hgδ : f ≤ δ := Nat.le_of_dvd hδ hg
  calc 78 * f + 1 ≤ f * 79 := by nlinarith
    _ ≤ δ * m := Nat.mul_le_mul hgδ hm

end CFSG.HardMathSupport.Cooperstein.Coordinator.TwE6
