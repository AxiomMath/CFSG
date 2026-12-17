module

public import CFSG.Quasithin.Background.B4Models
import CFSG.Mathlib.Combinatorics.SimpleGraph.IncMatrix

namespace CFSG.Quasithin.R3c23
open CFSG.Assembly.LowTwoRank

public theorem card_fixed_le_field {K : Type} [Field K] [Finite K] (g : ↥(StatedSL 2 K))
    (hg : g ≠ 1) :
    Nat.card {x : Multiplicative (Fin 2 → K) // natAct (StatedSL 2 K) g x = x} ≤ Nat.card K :=
  (Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun _ => Iff.rfl)).le.trans
    (card_fixed_le fun h => hg (Subtype.ext (Units.ext h)))

end CFSG.Quasithin.R3c23
