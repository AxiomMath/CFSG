module

public import CFSG.LieType.BorelTits.OrthogonalForm
import CFSG.CharacterTheory.Burnside
import CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb.OmegaPlusTop2

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LieType.BorelTits (orthGroup statedOmega_le_orthGroup)
open CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb.OmegaPlusCell (card_orthGroup_quadPlus_two)

public theorem s16k_isSolvable_orthGroup_quadPlus_two {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2) : Group.IsSolvable ↥(orthGroup (StatedQuadPlus 2 K)) := by
  have hcard : Nat.card ↥(orthGroup (StatedQuadPlus 2 K)) = 2 ^ 3 * 3 ^ 2 := by
    rw [card_orthGroup_quadPlus_two, hK]
    norm_num
  have : Fintype ↥(orthGroup (StatedQuadPlus 2 K)) := Fintype.ofFinite _
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, hcard])

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
