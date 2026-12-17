module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import CFSG.Quasithin.Background.JonesParshallWedge

namespace CFSG.Quasithin.B513N
open CFSG.Quasithin.JonesParshall

public theorem card_wedge5 : Nat.card (Multiplicative (⋀[ZMod 2]^2 (Fin 5 → ZMod 2))) = 2 ^ 10 := by
  rw [Nat.card_congr (Multiplicative.toAdd.trans (Equiv.ofBijective _
    (wedgeCoord_bijective (K := ZMod 2)))), Nat.card_fun, Nat.card_fin, Nat.card_zmod]

end CFSG.Quasithin.B513N
