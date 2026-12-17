module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.AltBig.Inputs
public import CFSG.Quasithin.Background.B69Cent

namespace CFSG.QuasithinUnique.L246C127.C127Block
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement

public theorem shapeCtxK_of_component {V : Type} [CommGroup V] [Finite V]
    (hComp : B69.AsB69ComponentK) (hV : ∀ v : V, v ^ 2 = 1)
    {X T M : Subgroup (MulAut V)} (hK : CFSG.SectionRank.IsKGroupCat ↥X)
    (h : MinParabolic X T M) (hO2 : pCoreOf 2 X = ⊥) (hFF : IsFFModule X)
    (hns : ¬ Group.IsSolvable ↥X) : B69.ShapeCtx X T M :=
  fun A L hA hL hLA W hW => hComp V hV X T M A L ⟨hK, h, hO2, hFF, hns, hA, hL, hLA⟩ W hW

end CFSG.QuasithinUnique.L246C127.C127Block
