module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Sporadic.Mathieu.M22

namespace CFSG.Quasithin.Vol2.Ch10.A312C
open CFSG.Quasithin
open CFSG.Blueprint
variable {Y : Type} [Group Y]

public theorem card_m22 (h : IsSporadic .M22 Y) :
    Nat.card Y = 443520 := by
  obtain ⟨φ⟩ := h; rw [Nat.card_congr φ.toEquiv]; exact CFSG.Sporadic.Mathieu.card_M22

end CFSG.Quasithin.Vol2.Ch10.A312C

namespace CFSG.Quasithin.H13
open CFSG.Blueprint
open CFSG.Quasithin

public theorem card_hat_M22 {X : Type} [Group X]
    (h : IsHat X (NativeSporadic.Carrier .M22)) : Nat.card X = 1330560 := by
  rw [Ch1Four.card_of_isHat' h]
  change Nat.card ↥NativeSporadic.M22 * 3 = 1330560
  rw [CFSG.Sporadic.Mathieu.card_M22]

end CFSG.Quasithin.H13
