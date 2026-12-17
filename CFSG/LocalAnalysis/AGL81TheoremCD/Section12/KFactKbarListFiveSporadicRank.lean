module

public import CFSG.LocalAnalysis.AGL81TheoremCD.Section12.KFactKbarListFiveTransport
import CFSG.Sporadic.McL.Simple
import CFSG.Sporadic.Fi22.Simple
import CFSG.Sporadic.Co1
import CFSG.Sporadic.Co2
import CFSG.Sporadic.Co3
import CFSG.Sporadic.HN
import CFSG.Sporadic.Fi24.Simple

public import CFSG.LocalAnalysis.SectionRank.Sporadic.Fi24prime
import CFSG.Sporadic.Ly.Primitive
import CFSG.Sporadic.ON.Simple
import Certificates.Kernel.LocalQT.SR.Co1
import Certificates.Kernel.LocalQT.SR.Co2
import Certificates.Kernel.LocalQT.SR.Co3
import Certificates.Kernel.LocalQT.SR.Fi22
import Certificates.Kernel.LocalQT.SR.HN
import Certificates.Kernel.LocalQT.SR.Ly
import Certificates.Kernel.LocalQT.SR.McL
import Certificates.Kernel.LocalQT.SR.ON
public import CFSG.Certificates.Kernel.BabyMonster.E35B
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2Fast
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
import CFSG.Monster.B.Final.Simple
public import Certificates.Data.CFSGNative.SectionRank.B
public meta import Certificates.Data.CFSGNative.SectionRank.B
public import Certificates.Data.CFSGNative.SectionRank.Co1
public meta import Certificates.Data.CFSGNative.SectionRank.Co1
public import Certificates.Data.CFSGNative.SectionRank.Co2
public meta import Certificates.Data.CFSGNative.SectionRank.Co2
public import Certificates.Data.CFSGNative.SectionRank.Co3
public meta import Certificates.Data.CFSGNative.SectionRank.Co3
public import Certificates.Data.CFSGNative.SectionRank.Fi22
public meta import Certificates.Data.CFSGNative.SectionRank.Fi22
public import Certificates.Data.CFSGNative.SectionRank.HN
public meta import Certificates.Data.CFSGNative.SectionRank.HN
public import Certificates.Data.CFSGNative.SectionRank.Ly
public meta import Certificates.Data.CFSGNative.SectionRank.Ly
public import Certificates.Data.CFSGNative.SectionRank.McL
public meta import Certificates.Data.CFSGNative.SectionRank.McL
public import Certificates.Data.CFSGNative.SectionRank.ON
public meta import Certificates.Data.CFSGNative.SectionRank.ON

public section

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12.KbarListFive

open CFSG.Open CFSG.Blueprint.NativeSporadic Subgroup

theorem false_of_rank_four_model {K S T : Type} [Group K] [Finite K] [Group S] [Finite S]
    [Group T] [Finite T] [IsSimpleGroup T] (hq : CFSG.IsQuasisimple K)
    (e : K ⧸ center K ≃* S) (a : K ≃* T)
    (hT : ∃ E : Subgroup T, IsElemAbelian 3 E ∧ Nat.card E = 3 ^ 4)
    {Y : Subgroup (MulAut S)} (hY : (MulAut.conj : S →* MulAut S).range ≤ Y)
    (hr : CFSG.Open.pRank 3 Y ≤ 3) : False := by
  have : IsSimpleGroup K := a.isSimpleGroup
  have hK := (pRank_top_le_of_centerQuotient hq e (by norm_num) hY).trans hr
  obtain ⟨E, hE, hc⟩ := hT
  have h4 : 4 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup T) :=
    CFSG.SectionRank.le_pRank (by norm_num) le_top hE hc
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num : 1 < 3) a] at h4
  omega

section Sporadic


theorem false_of_sporadic_rank_four {K S : Type} [Group K] [Finite K] [Group S] [Finite S]
    (hq : CFSG.IsQuasisimple K) (e : K ⧸ center K ≃* S) {s : TauCeti.SporadicName}
    (hs : s = .McL ∨ s = .Fi22 ∨ s = .Co1 ∨ s = .Co2 ∨ s = .Co3 ∨ s = .Ly ∨
      s = .B ∨ s = .HN ∨ s = .ONan ∨ s = .Fi24Prime) (hK : IsSporadic K s)
    {Y : Subgroup (MulAut S)} (hY : (MulAut.conj : S →* MulAut S).range ≤ Y)
    (hr : CFSG.Open.pRank 3 Y ≤ 3) : False := by
  obtain ⟨a⟩ := hK
  have : Finite (Carrier s) := Finite.of_equiv K a.toEquiv
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : IsSimpleGroup (Carrier .McL) := CFSG.Sporadic.McL.isSimpleGroup_McL
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.mcl_elem hY hr
  · have : IsSimpleGroup (Carrier .Fi22) := CFSG.Sporadic.Fi22.isSimpleGroup_Fi22
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.fi22_elem hY hr
  · have : IsSimpleGroup (Carrier .Co1) := CFSG.Sporadic.Co1.isSimpleGroup_Co1
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.co1_elem hY hr
  · have : IsSimpleGroup (Carrier .Co2) := CFSG.Sporadic.Co2.isSimpleGroup_Co2
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.co2_elem hY hr
  · have : IsSimpleGroup (Carrier .Co3) := CFSG.Sporadic.Co3.isSimpleGroup_Co3
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.co3_elem hY hr
  · have : IsSimpleGroup (Carrier .Ly) := CFSG.Sporadic.Ly.isSimpleGroup_Ly
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.ly_elem hY hr
  · have : IsSimpleGroup (Carrier .B) := CFSG.Monster.B.isSimpleGroup_B
    exact false_of_rank_four_model hq e a CFSG.KC.BM.E35Group.elemAbelian_three_four_B hY hr
  · have : IsSimpleGroup (Carrier .HN) := CFSG.Sporadic.HN.isSimpleGroup_HN
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.hn_elem hY hr
  · have : IsSimpleGroup (Carrier .ONan) := CFSG.Sporadic.ON.isSimpleGroup_ON
    exact false_of_rank_four_model hq e a CertificateChecks.KernelLocalQT.on_elem hY hr
  · have : IsSimpleGroup (Carrier .Fi24Prime) := CFSG.Sporadic.Fi24.isSimpleGroup_Fi24prime
    exact false_of_rank_four_model hq e a CFSG.SectionRank.Fi24prime_elementary_three_rank_four hY hr

end Sporadic

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12.KbarListFive

end
