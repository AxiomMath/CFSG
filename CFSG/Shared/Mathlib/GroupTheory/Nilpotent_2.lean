module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Fintype.Parity

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab

public theorem kl_eq_neg_one_of_not_isSquare : ∀ x : ZMod 3, ¬IsSquare x → x = -1 := by decide

end CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab
