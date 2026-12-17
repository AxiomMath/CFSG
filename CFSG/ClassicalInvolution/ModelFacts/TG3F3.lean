module

public import CFSG.ClassicalInvolution.ModelFacts.TG3Common
import CFSG.Mathlib.FieldTheory.Finite.GaloisField

public section

namespace CFSG.ClassicalInvolution.ModelFacts.TG3

local notation "𝔽₃" => GaloisField 3 1

theorem mul_self_ne_neg_one_three (a : 𝔽₃) : a * a ≠ -1 := by
  have h3 := three_eq_zero_three
  rcases eq_zero_or_one_or_neg_one_three a with rfl | rfl | rfl <;> intro h
  · have : (1 : 𝔽₃) = 0 := by linear_combination h
    exact one_ne_zero this
  · have : (2 : 𝔽₃) = 0 := by linear_combination h
    exact two_ne_zero_gf3 this
  · have : (2 : 𝔽₃) = 0 := by linear_combination h
    exact two_ne_zero_gf3 this

theorem exists_sq_add_sq_three (t : 𝔽₃) (ht : t ≠ 0) : ∃ a b : 𝔽₃, a * a + b * b = t := by
  have h3 := three_eq_zero_three
  rcases eq_zero_or_one_or_neg_one_three t with rfl | rfl | rfl
  · exact absurd rfl ht
  · exact ⟨1, 0, by ring⟩
  · exact ⟨1, 1, by linear_combination h3⟩

end CFSG.ClassicalInvolution.ModelFacts.TG3
