module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FinCases

namespace CFSG

public theorem vec_injective {ι : Type*} {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end CFSG

namespace CFSG

public theorem vec3_injective {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro k l hkl
  fin_cases k <;> fin_cases l <;> simp_all

end CFSG

namespace CFSG.KC.PlusRealizeK

public theorem nsq3 : ¬IsSquare (3 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

end CFSG.KC.PlusRealizeK
