module

public import CFSG.Certificates.Kernel.Co1F2Sound
public import Certificates.Data.Kernel.S63K.Pick
import CFSG.Certificates.Kernel.S63K.Pack

namespace CFSG.KC.D4QK
open CFSG.KC.S63K
open CFSG.KC.Co1F2
set_option exponentiation.threshold 600

public theorem beq_eqM (A B : Nat) : (unpackR 24 A == unpackR 24 B) = eqM A B := by
  rw [beq_unpackR]
  rfl

end CFSG.KC.D4QK
