
module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowBase

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowCheck
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixPermTools
public import CFSG.Sporadic.HeldB.InnerRestrict
public import CFSG.Sporadic.HeldB.OuterCentRestrict
public import CFSG.Sporadic.HeldB.AutModelCore
public import CFSG.Sporadic.HeldB.CertPChainData
public import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Sporadic.HeldB.InnerCheckInputs
public meta import CFSG.Sporadic.HeldB.InnerData
public meta import CFSG.Sporadic.HeldB.Common
public meta import CFSG.Sporadic.Schreier.MathieuOddCoreCentral
public import CFSG.Sporadic.HeldB.OuterArithCheckInputs
public meta import CFSG.Sporadic.HeldB.AutData
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Sporadic.HeldB.OuterCentCheckInputs
public meta import CFSG.Sporadic.HeldB.OuterCentAux
public meta import CFSG.Sporadic.HeldB.OuterArithCheck
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowData
public import CFSG.Sporadic.HeldB.InnerCheck
public import CFSG.Sporadic.HeldB.OuterArithCheck
public import CFSG.Sporadic.SmallOddCore.ClassSimple
public import CFSG.Sporadic.SuzOddCore.RestrictDefs
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowCheckInputs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import Certificates.Kernel.LocalComp.HeFix2329.Glue
import Certificates.Kernel.LocalComp.HeFix2329.Grp

public noncomputable section

namespace CFSG.ComponentClassification.GrSLit.HeldFix

open CFSG Subgroup CFSG.PSL3Four.Native CFSG.ComponentClassification.PSL3Four
  CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SuzOddCore CFSG.Sporadic.HeldB CFSG.Monster.B.Co2
  CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Schreier

theorem hfT_le_grp1 : hfT ≤ heInnerGrp1 := by
  rw [hfT, genGroup, closure_le]
  rintro _ ⟨j, hj, rfl⟩
  exact CertificateChecks.KernelLC.HeFix2329.tl_mem (hfTTabs_size ▸ hj)

theorem enumerates_hfT0 : Enumerates hfT0 hfT0Enum.tabs.toList :=
  enumerates_closure (genGroup_hA CertificateChecks.KernelLC.HeFix2329.tabRep_T0) (genGroup_hgens CertificateChecks.KernelLC.HeFix2329.tabRep_T0)
    hfSylow_check.2.2.2.2.2.2.2.2.1

theorem hfDelta32_points : PointsList 8330 32 hfDelta32 :=
  ⟨CertificateChecks.KernelLC.HeFix2329.hfDelta32_facts.1, CertificateChecks.KernelLC.HeFix2329.hfDelta32_facts.2.1, CertificateChecks.KernelLC.HeFix2329.hfDelta32_facts.2.2⟩

theorem hfT0_preserves :
    ∀ g ∈ hfT0, ∀ x : Fin 8330, (x : ℕ) ∈ hfDelta32 → (g x : ℕ) ∈ hfDelta32 :=
  genGroup_preserves (fun j hj => (CertificateChecks.KernelLC.HeFix2329.tabRep_T0 j hj).2) fun j hj =>
    hfSylow_check.2.2.2.2.2.2.2.2.2.2.1 j (hfT0Tabs_size ▸ hj)

theorem hfT_preserves :
    ∀ g ∈ hfT, ∀ x : Fin 8330, (x : ℕ) ∈ hfDelta32 → (g x : ℕ) ∈ hfDelta32 :=
  fun g hg => hfT0_preserves g (hfT_le_hfT0 hg)

@[expose] def hfPhi : hfT0 →* Equiv.Perm (Fin 32) := hfDelta32_points.restrHom hfT0 hfT0_preserves

@[expose] def hfPhiT : hfT →* Equiv.Perm (Fin 32) := hfDelta32_points.restrHom hfT hfT_preserves

theorem enumerates_hfPhi : Enumerates hfPhi.range hfT0Enum32.tabs.toList :=
  enumerates_range_restrHom hfDelta32_points hfT0_preserves (fun j hj => (CertificateChecks.KernelLC.HeFix2329.tabRep_T0 j hj).2)
    CertificateChecks.KernelLC.HeFix2329.hfSylow32_true.2.2.1

theorem enumerates_hfPhiT : Enumerates hfPhiT.range hfTEnum32.tabs.toList :=
  enumerates_range_restrHom hfDelta32_points hfT_preserves (fun j hj => (CertificateChecks.KernelLC.HeFix2329.tabRep_TT j hj).2)
    CertificateChecks.KernelLC.HeFix2329.hfSylow32_true.1

theorem hfPhi_injective : Function.Injective hfPhi :=
  injective_of_card_range hfPhi (by
    rw [enumerates_hfPhi.card, Array.length_toList, CertificateChecks.KernelLC.HeFix2329.hfSylow32_true.2.2.2.1, CertificateChecks.KernelLC.HeFix2329.card_T0])

theorem hfPhiT_injective : Function.Injective hfPhiT := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker, hfPhiT, PointsList.restrHom_eq_one_iff] at hg
  have h1 : hfPhi ⟨g, hfT_le_hfT0 g.2⟩ = hfPhi 1 := by
    rw [map_one, hfPhi, PointsList.restrHom_eq_one_iff]
    exact hg
  have h2 := hfPhi_injective h1
  have h3 : (g : Equiv.Perm (Fin 8330)) = 1 := by
    have := congrArg Subtype.val h2
    simpa only [OneMemClass.coe_one] using this
  rw [Subgroup.mem_bot]
  exact Subtype.ext (by simpa only [OneMemClass.coe_one] using h3)

theorem card_hfT : Nat.card hfT = 1024 := by
  rw [Nat.card_congr (MonoidHom.ofInjective hfPhiT_injective).toEquiv, enumerates_hfPhiT.card,
    Array.length_toList, CertificateChecks.KernelLC.HeFix2329.hfSylow32_true.2.1]

theorem hfT0_inf_heP : hfT0 ⊓ heP = hfT := by
  have hle : hfT ≤ hfT0 ⊓ heP := le_inf hfT_le_hfT0 CertificateChecks.KernelLC.HeFix2329.T_le_heP
  symm
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [card_hfT]
  have hdvd : Nat.card ↥(hfT0 ⊓ heP) ∣ 2 ^ 11 := by
    rw [show (2 : ℕ) ^ 11 = 2048 by norm_num, ← CertificateChecks.KernelLC.HeFix2329.card_T0]
    exact Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hge : 1024 ≤ Nat.card ↥(hfT0 ⊓ heP) := card_hfT ▸ Subgroup.card_le_of_le hle
  have hne : Nat.card ↥(hfT0 ⊓ heP) ≠ 2048 := by
    intro h
    have hEq : hfT0 ⊓ heP = hfT0 :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, CertificateChecks.KernelLC.HeFix2329.card_T0])
    exact CertificateChecks.KernelLC.HeFix2329.hfY_notMem (Subgroup.mem_inf.1 (hEq.symm ▸ hfY_mem_hfT0 : hfY ∈ hfT0 ⊓ heP)).2
  rw [hk'] at hge hne ⊢
  have hk10 : 10 ≤ k := by
    by_contra h
    push Not at h
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk11 : k ≠ 11 := fun h => hne (by rw [h]; norm_num)
  have : k = 10 := by omega
  rw [this]
  norm_num

end CFSG.ComponentClassification.GrSLit.HeldFix
