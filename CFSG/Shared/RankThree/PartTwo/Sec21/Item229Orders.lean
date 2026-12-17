module

public import CFSG.Open.PGLModelDefs
import CFSG.RankThree.PartTwo.Sec21.Item229Orders

namespace CFSG.RankThree.PartTwo.Sec19.Step1911Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Late
open CFSG.RankThree.PartTwo.Sec13
open CFSG.Assembly.RankThreeEven (projImage projSL projSU projSp projOmegaMinus)
open CFSG.Assembly.LowTwoRank (StatedProj StatedSL StatedSp StatedOmega StatedQuadMinus StatedClassicalModel)
open CFSG.Open (ordA ordTwistedD ordG2 ordTrialityD4)

public theorem card_projSU_four {b : ℕ} (hb : 1 ≤ b) :
    Nat.card (projSU 4 2 b) =
      (2 ^ b) ^ 6 * (((2 ^ b) ^ 2 - 1) * ((2 ^ b) ^ 3 + 1) * ((2 ^ b) ^ 4 - 1)) := by
  rw [Sec21.card_projSU le_rfl hb, show (4 - 1 : ℕ) = 3 by rfl, Sec21.ordTwistedA_three_eq hb]

end CFSG.RankThree.PartTwo.Sec19.Step1911Proof

namespace CFSG.RankThree.PartTwo.Sec8.Item86ResProof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projSL projSU projSp)

public theorem three_dvd_card_projSL_two {m : ℕ} (hm : 1 ≤ m) :
    3 ∣ Nat.card (projSL 2 (GaloisField 2 m)) := by
  rw [Sec21.card_projSL_two m hm]
  refine Dvd.dvd.mul_left ?_ _
  have h := Nat.sub_one_dvd_pow_sub_one 4 m
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num at h ⊢
  exact h

end CFSG.RankThree.PartTwo.Sec8.Item86ResProof
