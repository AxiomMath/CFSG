module

public import CFSG.Certificates.Kernel.Enum.Defs
import CFSG.Certificates.Kernel.Spor.PK.Basic

namespace CFSG.KC.U43Case
open CFSG.KC.Enum
open CFSG.KS

public theorem allN_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i < n, f i = g i) :
    allN n f = allN n g := by
  apply Bool.eq_iff_iff.mpr
  rw [CFSG.KS.PK.allN_iff, CFSG.KS.PK.allN_iff]
  exact ⟨fun H i hi => (h i hi) ▸ H i hi, fun H i hi => (h i hi).symm ▸ H i hi⟩

end CFSG.KC.U43Case
