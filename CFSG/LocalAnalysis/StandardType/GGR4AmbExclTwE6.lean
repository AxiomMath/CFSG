module

public import CFSG.LocalAnalysis.StandardType.GGR4JMeetKGDefs
public import CFSG.LocalAnalysis.StandardType.GGCorFourTwoTableB
public import CFSG.LocalAnalysis.StandardType.GGTableBThreeTBTwE6
public import CFSG.LocalAnalysis.StandardType.GGTableBThreeTBTwE6Holds
public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL48TBRkTwE6
public import Certificates.Certificate13657
public import Certificates.Certificate3951

public section

namespace CFSG.StandardType

open CFSG.Assembly

theorem ggR4AmbExcl_twE6 :
    GGR4AmbExcl fun lab => lab.tag = .twE6 ∧ ¬ 3 ∣ 2 ^ lab.n - 1 := by
  intro G _ _ B Bs x L D J hCfg hInner hCard hFact Γ _ _ C V _ _ ι φ h α hD hF4 hGen hmark
  have hmarkLab : GGInnerDiagOnLab GGTableBTwE6ThreeLabel 3 Bs L :=
    largeEvenMarking_mono (fun lab R _ I _ θ hP => by
      have h3 : 3 ∣ 2 ^ lab.n + 1 := by
        rcases ltqS1_three_dvd lab.n with h | h
        · exact absurd h hP.1.2
        · exact h
      refine ⟨⟨hP.1.1, rfl, h3⟩, Or.inr (Or.inl ⟨?_, ?_, h3⟩), hP.2.1, hP.2.2⟩
      · simp [LargeEvenUntwisted, hP.1.1]
      · rw [hP.1.1]; decide) hmark
  have h6 : 3 ^ 6 ≤ Nat.card Bs :=
    ggL48TwE6_pow_six_le_card ggTwE6ThreeBstarRankInput_holds hCfg hmarkLab
  rw [hCard] at h6
  norm_num at h6

end CFSG.StandardType

end
