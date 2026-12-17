module

public import CFSG.OddTranspositions.PartThree.Eleven.Minus.FrameCheck
import Certificates.Kernel.MinusFrame.SmallFacts

namespace CertificateChecks.KernelMinusFrame
open CFSG.OddTranspositions.PartThree
open CFSG.OddTranspositions.PartThree.MinusFrame
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Fischer
open CFSG.RankThree.Native

public theorem t0Chk : t0Check (t0Cert ()) = true := by
  have h : (t0Cert ()).pts.size = 16 := by rw [pin0, Array.size_ofFn, numsS.2.1]
  simp [t0Check, enum0, h]

end CertificateChecks.KernelMinusFrame

namespace CertificateChecks.KernelMinusFrame
open CFSG.OddTranspositions.PartThree
open CFSG.OddTranspositions.PartThree.MinusFrame
open CFSG.KS
open CFSG.KS.Prim
open CFSG.KS.Raw
open CFSG.KC.BfsPin
open CFSG.KC.PermPinK
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Fischer

public theorem frameMem : frameMemCheck (t0Cert ()) = true := by
  unfold frameMemCheck
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.1 hk
  have hk2 : k < CertificateChecks.KernelMinusEnum.ME.ng := by
    rw [CertificateChecks.KernelMinusEnum.nums.1]; exact hk'
  rw [CertificateChecks.KernelMinusEnum.bind.2 k hk2,
    any_pin pin0 (bfsK_canon S0.ok) (allN_spec CertificateChecks.KernelMinusEnum.kG k hk2)]
  exact allN_spec kFrameMem k hk'

end CertificateChecks.KernelMinusFrame

namespace CertificateChecks.KernelMinusFrame
open CFSG.OddTranspositions.PartThree
open CFSG.OddTranspositions.PartThree.MinusFrame
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Fischer
open CFSG.RankThree.Native

public theorem aChk : aCheck () = true := by
  unfold aCheck
  dsimp only
  have hsz : (aCert ()).pts.size = 60 := by rw [pinA, Array.size_ofFn, numsS.2.2.2.2.2]
  rw [enumA, hsz, aNotT, aSub, simpleA]
  rfl

end CertificateChecks.KernelMinusFrame
