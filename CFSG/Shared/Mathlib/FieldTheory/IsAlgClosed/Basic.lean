module

public import Mathlib.Algebra.Field.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.StandardType.KG87B
variable {Ω : Type*} [Field Ω]

public theorem cube_root_cases {ω c : Ω} (hω : ω ^ 2 + ω + 1 = 0) (hc : c ^ 3 = 1) :
    c = 1 ∨ c = ω ∨ c = ω ^ 2 := by
  have h : (c - 1) * (c - ω) * (c - ω ^ 2) = 0 := by
    linear_combination hc + (c - 1) * (ω - 1 - c) * hω
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
  · exact Or.inr (Or.inr (sub_eq_zero.1 h))

end CFSG.StandardType.KG87B
