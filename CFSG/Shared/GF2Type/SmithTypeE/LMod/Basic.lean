module

public import Certificates.Data.SmithL6Model
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.GF2Type.SmithTypeE.LMod.Basic
import CFSG.LargeExtraspecial.S14SMGBits

namespace CFSG.GF2Type.SmithTypeE.L6
open CFSG.SmithL6
open CFSG.GF2Type.SmithTypeE.LMod
open CFSG.SmithE (applyCols)
open CFSG.LargeExtraspecial.S14.SMG (applyCols_lt testBit_code)

public theorem applyCols_tv_lt {k : Nat} (hk : k < 1953) (c : Nat) :
    applyCols (tvCols k) c < 2 ^ 20 := by
  refine applyCols_lt (fun m hm => ?_) c
  have hm' : m < 20 := by simpa [CFSG.SmithL6.K.tvCols_size k] using hm
  exact (tvInv_parts hk m hm').1

end CFSG.GF2Type.SmithTypeE.L6
