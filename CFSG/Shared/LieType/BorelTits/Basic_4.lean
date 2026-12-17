module

public import CFSG.LocalAnalysis.EvenSmallLie.UnitarySix.YamadaDBasic
public import CFSG.Open.LocalVocabulary
import CFSG.LieType.BorelTits.Basic

namespace CFSG.LocalAnalysis.EvenBN.G2
open Subgroup
open CFSG.Open
open CFSG.EvenSmallLie.UnitarySix.YamadaD (oTwo le_oTwo oTwo_le isPGroup_oTwo le_normalizer_oTwo)
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem pCoreOf_two_eq_oTwo [Finite G] (H : Subgroup G) : pCoreOf 2 H = oTwo H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact le_antisymm (le_oTwo (LieType.BorelTits.pCoreOf_le 2 H)
      (LieType.BorelTits.le_normalizer_pCoreOf 2 H) (LieType.BorelTits.pCoreOf_isPGroup 2 H))
    (LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 (oTwo_le H) (le_normalizer_oTwo H)
      (isPGroup_oTwo H))

end CFSG.LocalAnalysis.EvenBN.G2
