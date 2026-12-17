module

public import CFSG.Sporadic.Schreier.MathieuOddCoreM24
public import CFSG.Monster.Schur.M24
public import Certificates.Certificate8045
import CFSG.Shared.Sporadic.Mathieu.M24

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.M24

theorem sporadicCaseOdd_M24
    (h32 : AS76b.Lemma32) (h33 : AS76b.Lemma33Three) :
    SporadicCaseOdd .M24 := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := Certificates.certificate8045
  exact sporadicCaseOdd_M24_ofC RankThree.PartTwo.Sec21.Item21Early2Proof.center_nativeM24_eq_bot
    (CFSG.Sporadic.Schreier.inner_eq_top_of_card_le RankThree.PartTwo.Sec21.Item21Early2Proof.center_nativeM24_eq_bot
      CFSG.Sporadic.Schreier.m24_mulAut_card)
    (oddMultiplier_of_noPerfectDoubleCover CFSG.Monster.Schur.noPerfectDoubleCover_nativeM24)
    h h32 h33

end CFSG.ComponentClassification.RankTwoSporadic.M24
