module

public import CFSG.LocalAnalysis.StandardType.GGA11NbrDefs
public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyA11C3D4
public import CFSG.LocalAnalysis.StandardType.GGSecFiveNonWeylOfKnown
public import CFSG.LocalAnalysis.StandardType.GGHalfFiveInputs
public import CFSG.LocalAnalysis.StandardType.GGTypeANbrKappaCard
import CFSG.Shared.LocalAnalysis.StandardType.GGSecFiveNonWeylOfKnown

public section

open CFSG CFSG.Assembly CFSG.Open CFSG.StandardType CFSG.StandardType.A8Coord Matrix

namespace CFSG.StandardType.A11

theorem a11NbrLabelInput_holds : A11NbrLabelInput := by
  intro hTP hRig hTCJ G _ _ B Bs x L D J y K φ₃ f n Φ ρ hctx y' K' hnb
  obtain ⟨hRest, hWide, -, -, -, -⟩ := hctx
  have hcfg : GGConfig 7 B Bs x L D J := hRest.1
  have hInn : GGInnerDiagAll 7 B Bs x L D J := hRest.2.2.1
  have hwide : GGSecFiveA11ConfigWide 7 B Bs x L D J := GGSecFiveA11Config.toWide hWide
  obtain ⟨hJΛ, hhasJ⟩ := hasLabel_J_of_a11Config_narrow hRig hTCJ hTP hcfg hInn hwide
  obtain ⟨labK, hlabK, hhasK, -⟩ := largeEvenMarking_exists_hasLabel (hInn.2 y' K' hnb)
  obtain ⟨jlab, klab, hjΛ, hkΛ, hrow, hhasJ1, hhasK1⟩ :=
    hTP G 7 B Bs x L D J y' K' hcfg hInn.1 (hInn.2 y' K' hnb) hnb ⟨.A, 2, 3⟩ labK hJΛ hlabK
      (Or.inr ⟨rfl, rfl⟩) hhasJ hhasK
  rcases ggLabelIso_typeA_cases hRig (r := 2) (f := 3) (by norm_num) hjΛ hJΛ hhasJ1 hhasJ with
      rfl | ⟨h23, -⟩
  · obtain ⟨t, r, n⟩ := klab
    rcases ggTablePRow_a23_right hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl hhasK1)
    · exact Or.inr (Or.inr (Or.inl hhasK1))
    · exact Or.inr (Or.inl (ggHasLabel_D3_iff_A3.1 hhasK1))
    · exact Or.inr (Or.inr (Or.inr hhasK1))
    · exact Or.inl (statedClassicalModel_of_hasLabel_typeA largeEvenInLambda2_a8 hhasK1)
  · omega

end CFSG.StandardType.A11

end
