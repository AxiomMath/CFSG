module

public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.RankThree.PartOne.Q1327S

theorem ne_seven_of_dvd_two_pow_add_one {p g : ℕ} (h : p ∣ 2 ^ g + 1) : p ≠ 7 := by
  rintro rfl
  exact not_seven_dvd_two_pow_add_one g h

end CFSG.RankThree.PartOne.Q1327S
