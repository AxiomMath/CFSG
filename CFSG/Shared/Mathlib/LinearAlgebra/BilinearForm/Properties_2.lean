module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Properties

namespace CFSG
open Module
variable {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] {β : LinearMap.BilinForm (ZMod 2) A}

public theorem alt_comm (hβ : β.IsAlt) (a b : A) : β a b = β b a := by
  rw [← hβ.neg_eq a b, ZMod.neg_eq_self_mod_two]

end CFSG
