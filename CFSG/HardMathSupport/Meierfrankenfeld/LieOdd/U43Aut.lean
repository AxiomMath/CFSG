
module

public import CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.U43AutBase

import Certificates.Kernel.U43Mod.Glue3962

public section

namespace CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.U43Aut

open CFSG.LieType.Multipliers.U43 CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.Certificates.Native CFSG.Certificates CFSG.Assembly.LowTwoRank CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.U43Inv

theorem autModel :
    ∃ e : (Nrm : Subgroup Gp) ≃* MulAut X₀,
      ∀ (a : (Nrm : Subgroup Gp)) (x : X₀), psi (e a x) = (a : Gp) * psi x * (a : Gp)⁻¹ :=
  ⟨autEquiv CertificateChecks.KernelU43Aut3962.autFacts3962, psi_autEquiv CertificateChecks.KernelU43Aut3962.autFacts3962⟩

theorem card_Nrm :
    Nat.card (Nrm : Subgroup Gp) = 26127360 := by
  obtain ⟨e, -⟩ := autModel
  have h1 : Nat.card (MulAut X₀) = Nat.card (MulAut Nsub) :=
    Nat.card_congr (MulAut.congr e0).toEquiv
  have h2 := card_mulAut_Nsub_le
  have h3 := le_card_Nrm CertificateChecks.KernelU43Aut3962.autFacts3962
  have h4 : Nat.card (Nrm : Subgroup Gp) = Nat.card (MulAut X₀) := Nat.card_congr e.toEquiv
  omega

end CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.U43Aut
