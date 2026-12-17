module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Walter.J1Props.Facts
import CFSG.Walter.Models

namespace CFSG.Quasithin.F134

public theorem card_carrier_J1 : Nat.card (CFSG.Blueprint.NativeSporadic.Carrier .J1) = 175560 := by
  change Nat.card CFSG.Blueprint.NativeSporadic.J1 = 175560
  rw [← Nat.card_congr CFSG.Walter.walterJ1EquivNative.toEquiv, CFSG.Walter.J1Props.J1_card]
  norm_num

end CFSG.Quasithin.F134
