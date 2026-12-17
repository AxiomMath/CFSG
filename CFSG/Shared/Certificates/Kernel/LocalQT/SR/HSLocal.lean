module

public import CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.LocalQT.SR.HSLocal

namespace CertificateChecks.KernelLocalQT
open CFSG.Blueprint
open CFSG.KC.LQT
open scoped commutatorElement
set_option maxRecDepth 100000

public theorem hs_sylow5 :
    ∃ x y h : NativeSporadic.HS,
      x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ ⁅x, y⁆ ≠ 1 ∧ Commute ⁅x, y⁆ x ∧ Commute ⁅x, y⁆ y ∧
      Nat.card (Subgroup.closure ({x, y} : Set NativeSporadic.HS)) = 5 ^ 3 ∧
      h * x * h⁻¹ = x ^ 3 * y ^ 0 * ⁅x, y⁆ ^ 0 ∧
      h * y * h⁻¹ = x ^ 0 * y ^ 3 * ⁅x, y⁆ ^ 0 ∧
      h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 4 := by
  have h := cub_sound _ CFSG.KD.LQT.HS5.lay_ok CFSG.KD.LQT.HS5.decA CFSG.KD.LQT.HS5.decB
    CFSG.KD.LQT.HS5.one CFSG.KD.LQT.HS5.steps CFSG.KD.LQT.HS5.cub
  rw [← CFSG.KD.LQT.HS5.LA_eq, ← CFSG.KD.LQT.HS5.LB_eq] at h
  exact h

end CertificateChecks.KernelLocalQT
