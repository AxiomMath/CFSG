module

public import CFSG.ClassicalGroups.Orthogonal.Eichler
public import Mathlib.Algebra.Field.ZMod
import CFSG.LargeExtraspecial.OrthoF2Eichler

namespace CFSG.GF2Type.Smith1980Orth
open Module
open QuadraticMap
open CFSG.LargeExtraspecial
open CFSG.ClassicalGroups.Orthogonal (eichler eichler_conj eichler_mul)
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}

public theorem eichler_comm_of_singular {a u : V} (ha : Q a = 0) (hu : Q u = 0)
    (hau : polar Q a u = 0) : eichler Q a u = eichler Q u a := by
  have hua : polar Q u a = 0 := by rw [polar_comm, hau]
  refine LinearEquiv.ext fun x => ?_
  rw [eichler_apply_zmod2 ha hau, eichler_apply_zmod2 hu hua, ha, hu]
  simp only [zero_mul, add_zero]
  abel

end CFSG.GF2Type.Smith1980Orth
