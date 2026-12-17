module

public import CFSG.LargeExtraspecial.S14SMGDefs
public import CFSG.LargeExtraspecial.SMod20Basic
import CFSG.LargeExtraspecial.S14SMGBits

namespace CFSG.GF2Type.SmithTypeE.L6
open CFSG.LargeExtraspecial.SMod20 (V decode eq_of_decode_eq)
open CFSG.LargeExtraspecial.S14.SMG (applyCols_lt testBit_code)

public theorem decode_code (v : V) : decode (CFSG.LargeExtraspecial.S14.SMG.code v) = v := by
  funext m
  rw [CFSG.LargeExtraspecial.SMod20.decode_apply, testBit_code]
  have key : ∀ a : ZMod 2, (if decide (a = 1) = true then (1 : ZMod 2) else 0) = a := by decide
  simpa [m.isLt] using key (v m)

end CFSG.GF2Type.SmithTypeE.L6
