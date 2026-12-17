module

public import CFSG.RankThree.PartTwo.Sec14.Std
import CFSG.RankThree.PartTwo.KFacts.KS14Orders
import CFSG.RankThree.PartTwo.Sec14.Concl142NHJInner
import CFSG.RankThree.PartTwo.Sec19.Step1914Tri

namespace CFSG.RankThree.PartTwo.Sec16.Proof1613
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec13
open CFSG.RankThree.PartTwo.Sec14
variable {G : Type} [Group G] [Finite G]

public theorem three_dvd_card_L {A L : Subgroup G} {c : G} (h : Sec14Std G A c L) :
    3 ∣ Nat.card L := by
  rcases (h.chosen136.2 c h.zpowers_mem_omegaA L h.mem_lA).1 with ⟨⟨φ⟩⟩ |
      ⟨p, e, hp, he, hiso⟩ | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · exact three_dvd_card_of_thetaQuot φ (by rw [KFacts.KS14.card_nativeJ2]; norm_num)
  · have h1 := Subgroup.card_quotient_dvd_card (aschbacherSolvableCore 3 ↥L)
    exact (Sec19.Step1914TriProof.three_dvd_card_of_isoLThreePi he hiso).trans h1
  · exact three_dvd_card_of_thetaQuot φ
      (by rw [KFacts.KS14.card_alternatingGroup_five_seven_ten.2.1]; norm_num)
  · exact three_dvd_card_of_thetaQuot φ (by rw [KFacts.KS14.card_nativeM22]; norm_num)
  · exact three_dvd_card_of_thetaQuot φ (by rw [KFacts.KS14.card_nativeM12]; norm_num)

end CFSG.RankThree.PartTwo.Sec16.Proof1613
