module

public import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.SporadicM11J1
public import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.SporadicM23
public import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.SporadicJ2HSRu
public import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.SporadicHeJ4
public import CFSG.Quasithin.Background.RonanG72Basic
import Certificates.Kernel.LocalQT.SR.Co1
import Certificates.Kernel.LocalQT.SR.Co2
import Certificates.Kernel.LocalQT.SR.Co3
import Certificates.Kernel.LocalQT.SR.Fi22
import Certificates.Kernel.LocalQT.SR.Fi23
import Certificates.Kernel.LocalQT.SR.HN
import Certificates.Kernel.LocalQT.SR.Ly
import Certificates.Kernel.LocalQT.SR.McL
import Certificates.Kernel.LocalQT.SR.ON
import Certificates.Kernel.LocalQT.SR.Suz
import Certificates.Kernel.LocalQT.SR.Th

public section

namespace CFSG.Quasithin.RonanG73

open CFSG.Quasithin CFSG.Quasithin.G11 CFSG.Open CFSG.Blueprint
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]


theorem false_of_sporadic_excluded
    {L Γ A : Subgroup (GLV V)} {m : ℕ} (h : G93Hyp Γ A L L m)
    (hq : CFSG.IsQuasisimple ↥L) (hSQT : CFSG.IsStronglyQuasithin ↥L)
    (s : TauCeti.SporadicName) (hs12 : s ≠ .M12) (hs22 : s ≠ .M22) (hs24 : s ≠ .M24)
    (he : Nonempty ((↥L ⧸ Subgroup.center ↥L) ≃* NativeSporadic.Carrier s)) : False := by
  obtain ⟨e⟩ := he
  have hodd := Background.Harris.CaseClassificationAndDescent.odd_card_center_of_irr h.H_irr
  have hnt : Nontrivial (↥L ⧸ Subgroup.center ↥L) := hq.2.1.toNontrivial
  cases s with
  | M11 => exact false_of_M11 h ⟨e⟩
  | M12 => exact hs12 rfl
  | M22 => exact hs22 rfl
  | M23 => exact false_of_M23 h ⟨e⟩
  | M24 => exact hs24 rfl
  | J1 => exact false_of_J1 h ⟨e⟩
  | J2 => exact false_of_J2 h ⟨e⟩
  | J4 => exact false_of_J4 h ⟨e⟩
  | HS => exact false_of_HS h ⟨e⟩
  | He => exact false_of_He h ⟨e⟩
  | Ru => exact false_of_Ru h ⟨e⟩
  | J3 => exact ((CFSG.SectionRank.J3_odd_central_quotient_exclusion hSQT _ le_rfl hodd).false
      e).elim
  | M => exact ((CFSG.SectionRank.M_nontrivial_central_quotient_exclusion hSQT _ le_rfl hnt).false
      e).elim
  | McL => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.mcl_elem).false e).elim
  | Suz => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.suz_elem).false e).elim
  | ONan => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.on_elem).false e).elim
  | Co1 => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.co1_elem).false e).elim
  | Co2 => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.co2_elem).false e).elim
  | Co3 => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.co3_elem).false e).elim
  | Fi22 => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.fi22_elem).false e).elim
  | Fi23 => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.fi23_elem).false e).elim
  | Fi24Prime => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _
      le_rfl CFSG.SectionRank.Fi24prime_elementary_three_rank_four).false e).elim
  | HN => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.hn_elem).false e).elim
  | Ly => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.ly_elem).false e).elim
  | Th => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CertificateChecks.KernelLocalQT.th_elem).false e).elim
  | B => exact ((CFSG.SectionRank.central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl
      CFSG.KC.BM.E35Group.elemAbelian_three_four_B).false e).elim

end CFSG.Quasithin.RonanG73
