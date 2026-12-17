module

public import CFSG.Certificates.Kernel.Co1F2Sound
public import Certificates.Data.CFSGNative.SectionRank.F2

namespace CFSG.KC.Ops2
open CFSG.SectionRank.Native
open CFSG.KC.Co1F2

public theorem eq_unpack {d A B : Nat} (h : Nat.beq A B = true) :
    (ops2 d).eq (unpackR d A) (unpackR d B) = true := by
  rw [Nat.eq_of_beq_eq_true h]
  exact beq_self_eq_true _

end CFSG.KC.Ops2
