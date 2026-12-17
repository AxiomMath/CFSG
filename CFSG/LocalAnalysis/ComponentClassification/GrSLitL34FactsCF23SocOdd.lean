module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsCF23SocBase
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafOddLie
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder

public section

namespace CFSG.ComponentClassification.GSThmB.Soc

open CFSG Subgroup CFSG.Assembly.LowTwoRank

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {α : G} {J : Subgroup G}

namespace Hyp

theorem false_of_oddLieType
    (h : Hyp N α J) (hGLS : CatLeaf.GLS3OddLieAutComponentsInput)
    (hodd : Blueprint.OddLieType N) : False := by
  have := h.simple
  exact (CatLeaf.not_held_not_L34_of_properFixedComponent_oddLie hGLS
    CatLeafProof.lieOrderFormulasInput h.nonabelian hodd h.properFixedComponent).2 h.isL34Type

theorem false_of_lieModel_odd
    (h : Hyp N α J) (hGLS : CatLeaf.GLS3OddLieAutComponentsInput) {t : StatedLieTag}
    {n p f : ℕ} (hm : Blueprint.LieModel N t n p f) (hp : p.Prime) (hp2 : p ≠ 2) : False :=
  h.false_of_oddLieType hGLS (Foote5.oddLieType_of_lieModel_ne_two hm hp hp2)

theorem false_of_alternating (h : Hyp N α J) {n : ℕ} (hn : 5 ≤ n)
    (θ : N ≃* alternatingGroup (Fin n)) : False :=
  CatLeaf.not_isL34Type_of_properFixedComponent_alternating hn θ h.properFixedComponent h.isL34Type

end Hyp

end CFSG.ComponentClassification.GSThmB.Soc
