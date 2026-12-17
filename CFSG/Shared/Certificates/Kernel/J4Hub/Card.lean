module

public import CFSG.Sporadic.J4.Group
import Certificates.Kernel.J4Hub.Card

namespace CertificateChecks.KernelJ4Hub
open CFSG.Sporadic.J4

public theorem card_J' : Nat.card J = 86775571046077562880 := by
  have hf := finite_J
  have hpos : 0 < Nat.card J := Nat.card_pos
  have h1 := card_J_le_xyt.trans bound_xyt.2
  exact le_antisymm h1 (Nat.le_of_dvd hpos card_dvd)

end CertificateChecks.KernelJ4Hub
