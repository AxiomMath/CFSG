module

public import CFSG.Sporadic.Bridge.BSurj
public import CFSG.Sporadic.Bridge.BPresentation
public import CFSG.YGroups.Y433.Bound
import Certificates.Kernel.B433Alt.Bound
import CFSG.Shared.Certificates.Kernel.B433Alt.Bound

public section

namespace CFSG.Sporadic.Bridge.B

theorem nonempty_mulEquiv
    :
    Nonempty (Blueprint.NativeSporadic.B ≃* TauCeti.SporadicName.B.Group) :=
  nonempty_mulEquiv_of_card_le finite_card_le.1 finite_card_le.2

end CFSG.Sporadic.Bridge.B
