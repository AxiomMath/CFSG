module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434D42Check
public import Certificates.Data.Kernel.D4LocalK
import CFSG.Certificates.Kernel.B3S3KSound
import CFSG.Certificates.Kernel.Spor.RawOrbEval

namespace CFSG.KC.D4Local
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.Misc.ArrEnum
open CFSG.KC.B3S3K
open CFSG.RankThree.PartTwo.Sec4.Item434D42

public theorem uFlag_eq {n w X u : ℕ} (hw : szOK n w = true) (hX : permB n w X = true)
    (hu : permB n w u = true) :
    uFlag n (unpack n w X) (unpack n w u) = uFlagK n w X (pw n w X 2) u := by
  unfold uFlag uFlagK
  rw [eqA_id hw hu, powEq_id hw hu 3, eqA_unpack' hw hu hX, pow_unpack' hw hX 2,
    eqA_unpack' hw hu (permB_ppow hw hX 2)]
  simp only [Orb.bAnd_eq, Bool.and_assoc]
  rfl

end CFSG.KC.D4Local
