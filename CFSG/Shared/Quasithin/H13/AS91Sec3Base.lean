module

public import CFSG.Quasithin.H13.AS91Sec3Base
public import CFSG.Quasithin.H13.AS91Sec5ToddDefs

namespace CFSG.Quasithin.H13.AS91.M24G
open scoped Pointwise
open CFSG.Quasithin.H.Mathieu
open CFSG.Monster.Code

public theorem octFun_maskFin_toW (o m : ℕ) :
    octFun (maskFin o) (toW 11 m) = ((popc 24 (o &&& actM liftECols m) : ℕ) : ZMod 2) := by
  rw [octFun_def, toAdd_toW, liftE_bvec, ← bvec_dotProduct]
  simp only [dotProduct, bvec_apply, maskFin]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : o.testBit i = true <;> simp [h]

end CFSG.Quasithin.H13.AS91.M24G
