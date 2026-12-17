module

public import CFSG.LocalAnalysis.SectionRank.SimpleList
public import CFSG.LocalAnalysis.SectionRank.Sporadic.Fi24prime
public import CFSG.LocalAnalysis.SectionRank.SporadicCatalogBase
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
public import CFSG.Certificates.Kernel.BabyMonster.E35B
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2Fast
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

namespace CFSG.QuasithinUnique.Setup.X1

open CFSG.SectionRank CFSG.Blueprint

section Exclusions

variable {G : Type} [Group G] [Finite G] (hSQT : CFSG.IsStronglyQuasithin G) (A : Subgroup G)
  [A.Normal] (hAZ : A ≤ Subgroup.center G)

include hSQT hAZ

theorem sectionRank_B_central_quotient_exclusion
    : IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .B) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CFSG.KC.BM.E35Group.elemAbelian_three_four_B

theorem sectionRank_Co1_Co2_central_quotient_exclusion
    :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Co1) ∧
      IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Co2) :=
  ⟨central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.co1_elem,
    central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.co2_elem⟩

theorem sectionRank_Co3_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Co3) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.co3_elem

theorem sectionRank_Fi22_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Fi22) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.fi22_elem

theorem sectionRank_Fi23_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Fi23) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.fi23_elem

theorem sectionRank_Fi24prime_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Fi24Prime) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ Fi24prime_elementary_three_rank_four

theorem sectionRank_HN_central_quotient_exclusion
    : IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .HN) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.hn_elem

theorem sectionRank_Ly_central_quotient_exclusion
    : IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Ly) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.ly_elem

theorem sectionRank_McL_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .McL) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.mcl_elem

theorem sectionRank_ON_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .ONan) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.on_elem

theorem sectionRank_Suz_central_quotient_exclusion :
    IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Suz) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.suz_elem

theorem sectionRank_Th_central_quotient_exclusion
    : IsEmpty (G ⧸ A ≃* NativeSporadic.Carrier .Th) :=
  central_quotient_exclusion_of_three_rank_four hSQT A hAZ CertificateChecks.KernelLocalQT.th_elem

end Exclusions

theorem unique_SQT_sporadic_eleven_candidate_restriction
    {Q : Type} [Group Q] [Finite Q]
    [Nontrivial Q] (hSQT : CFSG.IsStronglyQuasithin Q) (hrep : NativeSporadic.SporadicRep Q) :
    ∃ s : TauCeti.SporadicName, s ∈ sqtkSporadicNames ∧
      Nonempty (Q ≃* NativeSporadic.Carrier s) := by
  obtain ⟨s, ⟨e⟩⟩ := hrep
  refine ⟨s, ?_, ⟨e⟩⟩
  by_contra hs
  have e0 : Q ⧸ (⊥ : Subgroup Q) ≃* NativeSporadic.Carrier s := QuotientGroup.quotientBot.trans e
  have hnt : Nontrivial (Q ⧸ (⊥ : Subgroup Q)) :=
    (QuotientGroup.quotientBot (G := Q)).symm.injective.nontrivial
  have hodd : Odd (Nat.card (⊥ : Subgroup Q)) := by
    rw [Subgroup.card_bot]
    exact odd_one
  cases s with
  | M11 | M12 | M22 | M23 | M24 | J1 | J2 | J4 | HS | He | Ru =>
    exact hs (by simp [sqtkSporadicNames])
  | J3 => exact (J3_odd_central_quotient_exclusion hSQT ⊥ bot_le hodd).false e0
  | M => exact (M_nontrivial_central_quotient_exclusion hSQT ⊥ bot_le hnt).false e0
  | McL => exact (sectionRank_McL_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Suz => exact (sectionRank_Suz_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | ONan => exact (sectionRank_ON_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Co1 => exact (sectionRank_Co1_Co2_central_quotient_exclusion hSQT ⊥ bot_le).1.false e0
  | Co2 => exact (sectionRank_Co1_Co2_central_quotient_exclusion hSQT ⊥ bot_le).2.false e0
  | Co3 => exact (sectionRank_Co3_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Fi22 => exact (sectionRank_Fi22_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Fi23 => exact (sectionRank_Fi23_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Fi24Prime => exact (sectionRank_Fi24prime_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | HN => exact (sectionRank_HN_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Ly => exact (sectionRank_Ly_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | Th => exact (sectionRank_Th_central_quotient_exclusion hSQT ⊥ bot_le).false e0
  | B => exact (sectionRank_B_central_quotient_exclusion hSQT ⊥ bot_le).false e0

end CFSG.QuasithinUnique.Setup.X1
