module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Sporadic.Mathieu.M24

namespace CFSG.Quasithin.Vol2.Ch10.A312C
open CFSG.Quasithin
open CFSG.Blueprint
variable {Y : Type} [Group Y]

public theorem card_m24 (h : IsSporadic .M24 Y) :
    Nat.card Y = 244823040 := by
  obtain ⟨φ⟩ := h; rw [Nat.card_congr φ.toEquiv]; exact CFSG.Sporadic.Mathieu.card_M24

end CFSG.Quasithin.Vol2.Ch10.A312C
