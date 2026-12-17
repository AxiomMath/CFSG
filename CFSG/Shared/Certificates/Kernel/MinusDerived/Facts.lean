module

public import CFSG.OddTranspositions.PartThree.Eleven.Minus.DerivedCheck
import Certificates.Kernel.MinusDerived.Facts

namespace CertificateChecks.KernelMinusL
open CFSG.OddTranspositions.PartThree
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.BfsPin
open CFSG.Monster.B.Fischer
open CFSG.RankThree.Native

public theorem enum_ok : minusLEnumCheck (minusLEnum ()) = true := by
  have he : enumOK 65 minusLGens minusBase (minusLEnum ()) = true :=
    enumOK_of_bfsK_base (by rw [bind.1, nums.1])
      (fun k hk => bind.2 k (by rw [nums.1] at hk; exact hk)) perm PL.ok KernelMinusEnum.keysM kK
      (by rw [nums.2])
  unfold minusLEnumCheck
  rw [he, pinL, Array.size_ofFn, nums.2]
  rfl

end CertificateChecks.KernelMinusL

namespace CertificateChecks.KernelMinusL
open CFSG.OddTranspositions.PartThree
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Fischer

public theorem ptsSize : (minusLEnum ()).pts.size = 7800 := by rw [pinL, Array.size_ofFn, nums.2]

end CertificateChecks.KernelMinusL
