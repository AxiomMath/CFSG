module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtE68SporSylow
public import CFSG.LocalAnalysis.ComponentInitial.AlternatingLocalComponents

public section

namespace CFSG.Quasithin.E6.Spor

open Subgroup CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.E6 CFSG.Quasithin.E6.Bar
  CFSG.Quasithin.E6.Inn CFSG.Blueprint

theorem e68CentCompSpor_of
    (hsimp : ∀ s : TauCeti.SporadicName, Ch1.IsLemma115SporadicName s →
      IsSimpleGroup (NativeSporadic.Carrier s))
    (hfix : ∀ s : TauCeti.SporadicName, Ch1.IsLemma115SporadicName s →
      InvolFixInner (NativeSporadic.Carrier s))
    (hc : ∀ s : TauCeti.SporadicName, Ch1.IsLemma115SporadicName s →
      Cent2NoComp (NativeSporadic.Carrier s)) : E68CentCompSpor := by
  intro Y _ _ L R K z u hF h hK
  exfalso
  obtain ⟨⟨s, hs, ⟨e⟩⟩, -⟩ := hF
  have hsim : IsSimpleGroup (NativeSporadic.Carrier s) := hsimp s hs
  have hsimL : IsSimpleGroup (↥L ⧸ CFSG.pCore 2 ↥L) := e.isSimpleGroup
  have hZ : center ↥L = CFSG.pCore 2 ↥L := H13.KGAutCover.center_eq_pCore h.quasisimple hsimL
  let e' : Qbar L ≃* NativeSporadic.Carrier s := (QuotientGroup.quotientMulEquivOfEq hZ).trans e
  exact not_isComponentIn_of_cent2 h (InvolFixInner.of_mulEquiv e' (hfix s hs))
    (Cent2NoComp.of_mulEquiv e' (hc s hs)) K hK

end CFSG.Quasithin.E6.Spor
