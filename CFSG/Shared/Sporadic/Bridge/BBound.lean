module

public import CFSG.Blueprint.NativeSporadic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import CFSG.Sporadic.Bridge.BBound
import CFSG.Sporadic.Bridge.Co1Surj
import CFSG.Sporadic.Bridge.Co3Surj
import CFSG.Sporadic.Bridge.Fi22Surj
import CFSG.Sporadic.Bridge.Fi23Surj
import CFSG.Sporadic.Bridge.Fi24Surj
import CFSG.Sporadic.Bridge.HNSurj
import CFSG.Sporadic.Bridge.HSSurj
import CFSG.Sporadic.Bridge.HeSurj
import CFSG.Sporadic.Bridge.J1
import CFSG.Sporadic.Bridge.J2
import CFSG.Sporadic.Bridge.J3Surj
import CFSG.Sporadic.Bridge.J4Surj
import CFSG.Sporadic.Bridge.LySurj
import CFSG.Sporadic.Bridge.M11
import CFSG.Sporadic.Bridge.M12
import CFSG.Sporadic.Bridge.M22
import CFSG.Sporadic.Bridge.M23Surj
import CFSG.Sporadic.Bridge.M24Surj
import CFSG.Sporadic.Bridge.ONSurj
import CFSG.Sporadic.Bridge.RuSurj
import CFSG.Sporadic.Bridge.SuzSurj
import CFSG.Sporadic.Bridge.ThSurj
import CFSG.Sporadic.Bridge.Y322Central
import CFSG.Sporadic.Presentation.Co2Exact
import CFSG.Sporadic.Presentation.McLExact

namespace CFSG.RankThree.PartOne.TCB
open TauCeti

public theorem nonempty_carrier_mulEquiv_group
    (s : SporadicName) : Nonempty (CFSG.Blueprint.NativeSporadic.Carrier s ≃* s.Group) := by
  cases s
  case M11 => exact CFSG.Sporadic.Bridge.M11.nonempty_mulEquiv
  case M12 => exact CFSG.Sporadic.Bridge.M12.nonempty_mulEquiv
  case M22 => exact CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv
  case J1 => exact CFSG.Sporadic.Bridge.J1.nonempty_mulEquiv
  case J2 => exact CFSG.Sporadic.Bridge.J2.nonempty_mulEquiv
  case ONan => exact CFSG.Sporadic.Bridge.ON.nonempty_mulEquiv
  case M23 => exact CFSG.Sporadic.Bridge.M23.nonempty_mulEquiv
  case Fi23 => exact CFSG.Sporadic.Bridge.Fi23.nonempty_mulEquiv
  case Co3 => exact CFSG.Sporadic.Bridge.Co3.nonempty_mulEquiv
  case HN => exact CFSG.Sporadic.Bridge.HN.nonempty_mulEquiv
  case J3 => exact CFSG.Sporadic.Bridge.J3.nonempty_mulEquiv
  case Suz => exact CFSG.Sporadic.Bridge.Suz.nonempty_mulEquiv
  case Co1 => exact CFSG.Sporadic.Bridge.Co1.nonempty_mulEquiv
  case HS => exact CFSG.Sporadic.Bridge.HS.nonempty_mulEquiv
  case M24 => exact CFSG.Sporadic.Bridge.M24.nonempty_mulEquiv
  case Fi24Prime => exact CFSG.Sporadic.Bridge.Fi24.nonempty_mulEquiv
  case Ly => exact CFSG.Sporadic.Bridge.Ly.nonempty_mulEquiv
  case He => exact CFSG.Sporadic.Bridge.He.nonempty_mulEquiv
  case Th => exact CFSG.Sporadic.Bridge.Th.nonempty_mulEquiv
  case J4 => exact CFSG.Sporadic.Bridge.J4.nonempty_mulEquiv
  case McL => exact CFSG.Sporadic.Bridge.McL.nonempty_mulEquiv
  case Ru => exact CFSG.Sporadic.Bridge.Ru.nonempty_mulEquiv
  case Co2 => exact CFSG.Sporadic.Bridge.Co2.nonempty_mulEquiv
  case Fi22 => exact CFSG.Sporadic.Bridge.Fi22.nonempty_mulEquiv
  case B => exact CFSG.Sporadic.Bridge.B.nonempty_mulEquiv
  case M => exact CFSG.Sporadic.Bridge.Y443.nonempty_mulEquiv

end CFSG.RankThree.PartOne.TCB
