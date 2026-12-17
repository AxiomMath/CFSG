module

public import CFSG.LieType.Chevalley.WeylRoots
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Monster.B.Geometry.F4Weyl

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem crossExc_not_dvd_card_weylGroup_F4
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ∣ Nat.card (WeylGroup Tag.F4) := by
  rw [Monster.B.Geometry.card_f4WeylGroup,
    show (1152 : ℕ) = 2 ^ 7 * 3 ^ 2 from rfl]
  exact crossExc_not_dvd_two_pow_mul_three_pow hp hp5 7 2

end CFSG.LocalAnalysis.RankFourTheoremC
