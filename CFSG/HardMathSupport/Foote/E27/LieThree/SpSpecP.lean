
module


public import CFSG.HardMathSupport.Foote.E27.LieThree.SpQuot
import Certificates.Kernel.E27Lie.Sp63Facts

public section

namespace CFSG.HardMathSupport.Foote.E27

open Matrix Subgroup CFSG.Assembly.LowTwoRank CFSG.Sporadic.He.Native TauCeti

section Certificates

variable {X : Type} [Group X] [Finite X] {K R T : Subgroup X} {z : X}

theorem E27Config.false_of_psp_three_three (h : E27Config X K R T z) (hz : z ∈ K) {F : Type}
    [Field F] [Finite F] (hF : Nat.card F = 3) (eK : ↥K ≃* StatedProj (StatedSp 3 F)) : False := by
  obtain ⟨S, hS, hprop⟩ := CertificateChecks.KernelE27Lie.Sp63.sp63_sylow
  exact h.false_of_psp_three hz (by norm_num) hF eK S hS hprop

end Certificates

end CFSG.HardMathSupport.Foote.E27
