module

public import CFSG.LocalAnalysis.SectionRank.SimpleList
public import CFSG.LocalAnalysis.SectionRank.Sporadic.Fi24prime
import Certificates.Kernel.LocalQT.SR.Co1
import Certificates.Kernel.LocalQT.SR.Co2
import Certificates.Kernel.LocalQT.SR.Co3
import Certificates.Kernel.LocalQT.SR.Fi22
import Certificates.Kernel.LocalQT.SR.Fi23
import Certificates.Kernel.LocalQT.SR.HN
import Certificates.Kernel.LocalQT.SR.J3
import Certificates.Kernel.LocalQT.SR.Ly
import Certificates.Kernel.LocalQT.SR.McL
import Certificates.Kernel.LocalQT.SR.ON
import Certificates.Kernel.LocalQT.SR.Suz
import Certificates.Kernel.LocalQT.SR.Th
public import CFSG.Certificates.Kernel.BabyMonster.E35B
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2Fast
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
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
public import Certificates.Data.CFSGNative.SectionRank.Fi23
public meta import Certificates.Data.CFSGNative.SectionRank.Fi23
public import Certificates.Data.CFSGNative.SectionRank.HN
public meta import Certificates.Data.CFSGNative.SectionRank.HN
public import Certificates.Data.CFSGNative.SectionRank.J3
public meta import Certificates.Data.CFSGNative.SectionRank.J3
public import Certificates.Data.CFSGNative.SectionRank.Ly
public meta import Certificates.Data.CFSGNative.SectionRank.Ly
public import Certificates.Data.CFSGNative.SectionRank.McL
public meta import Certificates.Data.CFSGNative.SectionRank.McL
public import Certificates.Data.CFSGNative.SectionRank.ON
public meta import Certificates.Data.CFSGNative.SectionRank.ON
public import Certificates.Data.CFSGNative.SectionRank.Suz
public meta import Certificates.Data.CFSGNative.SectionRank.Suz
public import Certificates.Data.CFSGNative.SectionRank.Th
public meta import Certificates.Data.CFSGNative.SectionRank.Th

public section

namespace CFSG.SectionRank

open CFSG.Open CFSG.Blueprint

theorem exists_rank_ge_three_of_four {T : Type} [Group T]
    (h : ∃ E : Subgroup T, IsElemAbelian 3 E ∧ Nat.card E = 3 ^ 4) :
    ∃ E : Subgroup T, IsElemAbelian 3 E ∧ ∃ k : ℕ, 3 ≤ k ∧ Nat.card E = 3 ^ k :=
  let ⟨E, hE, hc⟩ := h
  ⟨E, hE, 4, by norm_num, hc⟩

theorem sporadicThreeRankWitnesses :
    SporadicThreeRankWitnesses := by
  intro s hs hM
  cases s with
  | M11 | M12 | M22 | M23 | M24 | J1 | J2 | J4 | HS | He | Ru =>
    exact absurd (by simp [sqtkSporadicNames]) hs
  | M => exact absurd rfl hM
  | J3 =>
    obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.j3_elem
    exact ⟨E, hE, 3, le_rfl, hc⟩
  | McL => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.mcl_elem
  | Suz => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.suz_elem
  | ONan => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.on_elem
  | Co1 => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.co1_elem
  | Co2 => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.co2_elem
  | Co3 => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.co3_elem
  | Fi22 => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.fi22_elem
  | Fi23 => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.fi23_elem
  | Fi24Prime => exact exists_rank_ge_three_of_four Fi24prime_elementary_three_rank_four
  | HN => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.hn_elem
  | Ly => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.ly_elem
  | Th => exact exists_rank_ge_three_of_four CertificateChecks.KernelLocalQT.th_elem
  | B => exact exists_rank_ge_three_of_four CFSG.KC.BM.E35Group.elemAbelian_three_four_B

end CFSG.SectionRank
