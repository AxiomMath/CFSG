module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import CFSG.Mathlib.RingTheory.LocalRing.Defs

namespace CFSG.LocalAnalysis.GLTheoremA.S2019

public theorem sq_inv_sub_one_eq_zero_gl {E M : Type*} [CommRing E] [AddCommGroup M] [Module E M]
    (u : LinearMap.GeneralLinearGroup E M) (hu : ((u : M →ₗ[E] M) - 1) ^ 2 = 0) :
    (((u⁻¹ : LinearMap.GeneralLinearGroup E M) : M →ₗ[E] M) - 1) ^ 2 = 0 :=
  sq_inv_sub_one_eq_zero u hu

end CFSG.LocalAnalysis.GLTheoremA.S2019
