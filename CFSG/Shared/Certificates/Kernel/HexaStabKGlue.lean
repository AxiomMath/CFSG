module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Certificates.Data.CFSGNative.SmallOddCore.Check
import CFSG.Certificates.Kernel.HexaStabKGlue

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

public theorem natArr_ofFn {f : Nat → Nat} (hf : ∀ x < 20520, f x < 20520) :
    CFSG.Sporadic.SmallOddCore.Native.natArr
        (Array.ofFn (n := 20520) fun i => UInt32.ofNat (f i.val)) =
      unpack 20520 15 (pmk 20520 15 f) := by
  rw [CFSG.KC.HexaStabK.unpack_pmk (by norm_num) fun x hx => lt_trans (hf x hx) (by norm_num)]
  unfold CFSG.Sporadic.SmallOddCore.Native.natArr
  rw [Array.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (lt_trans (hf i.val i.2) (by norm_num))

end CertificateChecks.KernelSchreierFam.J3CqBind
