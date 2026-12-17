module

public import CFSG.Assembly.Defs
import Certificates.Kernel.Co1M.G16956
public import CFSG.Blueprint.NativeSporadic

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1Thirteen

@[expose] def NoEvenNormalizer {K : Type*} [Group K] (x : K) : Prop :=
  ∀ g ∈ Subgroup.centralizer ({x} : Set K), ∀ z ∈ Subgroup.centralizer ({x} : Set K),
    orderOf z = 3 → g * z * g⁻¹ ∈ Subgroup.zpowers z → g ^ 39 = 1

theorem co1_thirteen_facts
    (x : CFSG.Blueprint.NativeSporadic.Co1) (hx : orderOf x = 13) :
    Nat.card (Subgroup.centralizer ({x} : Set CFSG.Blueprint.NativeSporadic.Co1)) = 156 ∧
      NoEvenNormalizer x :=
  CertificateChecks.KernelCo1M.co1_thirteen_k x hx

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1Thirteen
