module

public import CFSG.ClassicalInvolution.Phan.PhanS4Std
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace CFSG.ClassicalInvolution.PhanB3.S.Std.D
open CFSG.ClassicalInvolution.PhanB3.S.Std
variable {K : Type} [Field K]

public theorem finrank_vec : Module.finrank K (Vec K) = 7 := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp

end CFSG.ClassicalInvolution.PhanB3.S.Std.D
