module

public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19IdentLieBase
public import CFSG.Sporadic.Schreier.TitsComponent
public import CFSG.Sporadic.Schreier.TitsAutD
public import CFSG.Sporadic.Schreier.TitsOuter

public section

namespace CFSG.QuasithinUnique.Id2519

open CFSG.Sporadic.Schreier.Tits CFSG.ComponentClassification.OuterAutomorphisms

theorem tabIdentFor_tits
    : TabIdentFor @Ident.FamTits := by
  intro G _ _ X K t hs hX
  obtain ⟨hsimple, hmodel⟩ := hX
  obtain ⟨e⟩ := titsModelEquiv ↥X 2 1 hmodel
  exfalso
  exact hs.false_of_all_inner hsimple e GH74.Generic.S45.titsD_involutory_aut_inner'
    (fun y hy B => titsD_involution_centralizer_component_free y hy B)

end CFSG.QuasithinUnique.Id2519
