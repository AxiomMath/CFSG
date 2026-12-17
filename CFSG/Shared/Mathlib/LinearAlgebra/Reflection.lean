module

public import Certificates.Data.SUSmallBase
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Reflection

namespace CFSG.StandardType.HdRo7SU.Small

public lemma hdRo7SmAxis_refl_involution {m : ℕ} {r : SMGL m} {u : SMV m}
    {φ : Module.Dual (ZMod 3) (SMV m)} (hr : SMRefl r u φ) : r * r = 1 := by
  have h1 : r = Module.reflection hr.1 := LinearEquiv.ext fun v => by
    rw [hr.2 v, Module.reflection_apply]
  rw [h1]
  nth_rewrite 1 [← Module.reflection_symm hr.1]
  exact inv_mul_cancel _

end CFSG.StandardType.HdRo7SU.Small
