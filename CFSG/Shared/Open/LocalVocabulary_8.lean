module

public import CFSG.Certificates.Kernel.Lie.CT.Core
public import Certificates.Data.Kernel.Spor.Chain
import CFSG.Monster.B.Co2.PermArr
import CFSG.Open.LocalVocabulary

namespace CFSG.KC.O8.LeviPf
open CFSG.KLie.CT
open CFSG.KC.Enum
open CFSG.KS

public theorem fget_pg (X i w : ℕ) : fget X i w = pg w (mask w) X i := by
  have e : Nat.mul i w = Nat.mul w i := Nat.mul_comm i w
  change Nat.land (Nat.shiftRight X (Nat.mul i w)) (maskN w) =
    Nat.land (Nat.shiftRight X (Nat.mul w i)) (mask w)
  rw [e]
  rfl

end CFSG.KC.O8.LeviPf
