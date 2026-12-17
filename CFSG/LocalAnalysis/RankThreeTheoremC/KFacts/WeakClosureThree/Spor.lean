module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureThree.SporJ3
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureThree.SporM
public import CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicBMData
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
import CFSG.Shared.Open.LocalVocabulary_9

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree

open CFSG.Open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

theorem dichThreeAt_of_elemAbelian_mulEquiv {K L : Type} [Group K] [Finite K] [Group L]
    (e : K ≃* L) (h : ∃ E : Subgroup L, IsElemAbelian 3 E ∧ Nat.card E = 3 ^ 4) :
    DichThreeAt K := by
  obtain ⟨E, hE, hc⟩ := h
  exact dichThreeAt_of_elemAbelian (E := E.map e.symm.toMonoidHom)
    ((isElemAbelian_map_iff_of_injective _ e.symm.injective E).2 hE)
    (by rw [Subgroup.card_map_of_injective e.symm.injective, hc])

section Spor


theorem dichThreeSpor_holds
    : DichThreeSpor := by
  intro K _ _ hs hnab ⟨s, ⟨e⟩⟩ h3
  have : Finite (NativeSporadic.Carrier s) := Finite.of_equiv K e.toEquiv
  have hcard : Nat.card K = Nat.card (NativeSporadic.Carrier s) := Nat.card_congr e.toEquiv
  by_cases hone : SporadicOnePair s 3
  · rcases hone with ⟨-, hs'⟩ | ⟨h5, -⟩ | ⟨h7, -⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact dichThreeAt_of_J3 e
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.mcl_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.suz_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.on_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.co3_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.co2_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.co1_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e
          CertificateChecks.KernelLocalQT.fi22_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e
          CertificateChecks.KernelLocalQT.fi23_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e
          CFSG.SectionRank.Fi24prime_elementary_three_rank_four
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.hn_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.ly_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CertificateChecks.KernelLocalQT.th_elem
      · exact dichThreeAt_of_elemAbelian_mulEquiv e CFSG.KC.BM.E35Group.elemAbelian_three_four_B
      · exact dichThreeAt_of_M e
    · omega
    · omega
  · rcases offPair_carrier CFSG.HardMathSupport.Timmesfeld.Coordinator.sporadicBMData_holds s 3
      Nat.prime_three (by norm_num) hone with h | ⟨h4, hp⟩
    · exact dichThreeAt_of_not_dvd_27 (by rw [hcard]; simpa using h)
    · exact dichThreeAt_of_pair (by rw [hcard]; simpa using h4)
        (hp.map e.symm.toMonoidHom e.symm.injective)

end Spor

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree
