module

public import CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.LocalQT.SR.J2Local

namespace CertificateChecks.KernelLocalQT
open CFSG.Blueprint
open CFSG.KC.LQT
open scoped commutatorElement
set_option maxRecDepth 100000

public theorem j2_sylow3 :
    ∃ x y h : NativeSporadic.J2,
      x ^ 3 = 1 ∧ y ^ 3 = 1 ∧ ⁅x, y⁆ ≠ 1 ∧ Commute ⁅x, y⁆ x ∧ Commute ⁅x, y⁆ y ∧
      Nat.card (Subgroup.closure ({x, y} : Set NativeSporadic.J2)) = 3 ^ 3 ∧
      h * x * h⁻¹ = x ^ 2 * y ^ 1 * ⁅x, y⁆ ^ 2 ∧
      h * y * h⁻¹ = x ^ 1 * y ^ 0 * ⁅x, y⁆ ^ 0 ∧
      h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 2 := by
  have h := cub_sound _ CFSG.KD.LQT.J23.lay_ok CFSG.KD.LQT.J23.decA CFSG.KD.LQT.J23.decB
    CFSG.KD.LQT.J23.one CFSG.KD.LQT.J23.steps CFSG.KD.LQT.J23.cub
  rw [← CFSG.KD.LQT.J23.LA_eq, ← CFSG.KD.LQT.J23.LB_eq] at h
  exact h

end CertificateChecks.KernelLocalQT
