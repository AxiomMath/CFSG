module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.LocalAnalysis.AGLEmbedding.OneSmallSmallPGen
import CFSG.LocalAnalysis.EvenSmallLie.UnitarySix.YamadaInputsSylow

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12
open CFSG.AGLEmbedding
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem exists_order_three_centralizing_of_isSylowOf {O P S : Subgroup G}
    (hSyl : CFSG.ABGLocalTools.IsSylowOf 3 S P) (hOP : O ≤ P)
    (hPN : P ≤ Subgroup.normalizer (O : Set G)) (hdvd : 3 ∣ Nat.card O) :
    ∃ r ∈ S ⊓ O, (∀ s ∈ S, s * r = r * s) ∧ orderOf r = 3 :=
  exists_central_order_three_of_le_normalizer hSyl.isPGroup inf_le_left
    ((le_inf Subgroup.le_normalizer (hSyl.le.trans hPN)).trans
      Subgroup.inf_normalizer_le_normalizer_inf)
    (ne_bot_inf_of_isSylowOf_of_three_dvd hSyl hOP hPN hdvd)

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12
