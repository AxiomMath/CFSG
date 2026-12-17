module

public import CFSG.Certificates.Kernel.GGToral.PkTwistWalk

public section

namespace CFSG.KC.GGToral

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.HardMathSupport.Timmesfeld.CrossChar
  CFSG.StandardType CFSG.StandardType.StepTwoToralCert


theorem pkSplit_sound {τ : Tag} {p : ℕ} (hp : p.Prime) {D : List ℕ}
    (hc : pkCheck (pkTheta τ) D = true) (hh : pkHead τ.rootCertificate.roots D = true)
    (ht : pkTag τ p 0 D = true) : SplitCertSpec τ p ⊤ := by
  intro μ hμ _ hμ0 O hO hcard D hD
  exact caseFacts_certConcl hp (CFSG.KC.GGToral.pkSplit_caseFacts hp hc hh ht μ hμ hμ0 O hO) hD hcard

theorem pkTwist_sound {p : ℕ} (hp : p.Prime) {D : List ℕ} (hc : pkCheck [] D = true)
    (hh : pkHead Tag.E6.rootCertificate.roots D = true) (ht : pkTag .E6 p 1 D = true) :
    TwistCertSpec p e6Gamma := by
  intro b hb hb0 O hO hcard D hD
  exact caseFacts_certConcl hp (CFSG.KC.GGToral.pkTwist_caseFacts hp hc hh ht b hb hb0 O hO) hD hcard

end CFSG.KC.GGToral
