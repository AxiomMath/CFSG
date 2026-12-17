module

public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Commute.Hom

namespace CFSG
variable {P : Type*} [Group P]

public theorem cC_cube {a : MulAut P} (ha : a ^ 3 = 1) (x : P) : a (a (a x)) = x := by
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← pow_three', ha]
  rfl

end CFSG

namespace CFSG
variable {W : Type} [CommGroup W] {z : MulAut W}

public theorem apply_comm {g : MulAut W} (hg : g * z = z * g) (v : W) : g (z v) = z (g v) := by
  have := congrArg (fun k : MulAut W => k v) hg
  simpa only [MulAut.mul_apply] using this

end CFSG

namespace CFSG.KC.BM.E35Group
variable {G : Type*} [Group G]

public theorem commute_conj {a b : G} (h : Commute a b) (u : G) :
    Commute (u⁻¹ * a * u) (u⁻¹ * b * u) := by
  have e := h.map (MulAut.conj u⁻¹).toMonoidHom
  simpa [MulAut.conj_apply] using e

end CFSG.KC.BM.E35Group
