module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Open.PGLModelDefs
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.RankThree.PartTwo.Sec4.Item47Bridges

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.RankThreeEven (projSL)
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher (higher_linear_outer_order_divides_field_gcd_bound)
open Matrix

public theorem not_three_dvd_card_outer_projSL4 :
    ¬ 3 ∣ Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer
      (projSL 4 (GaloisField 2 2))) := by
  intro h3
  have hd := higher_linear_outer_order_divides_field_gcd_bound (k := GaloisField 2 2) (p := 2)
    (f := 2) (n := 4) Nat.prime_two (by norm_num) (by norm_num) (GaloisField.card 2 2 (by norm_num))
  rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence
    (projSLEquivProjectiveSL 4 (GaloisField 2 2))).toEquiv] at h3
  norm_num at hd
  have := h3.trans hd
  norm_num at this

end CFSG.RankThree.PartTwo.Sec4.RonanK432

namespace CFSG.RankThree.PartTwo.Late
open CFSG.Assembly.RankThreeEven (projSL)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.LocalAnalysis.ComponentInitial

public theorem card_outer_projSL_three_odd {n : ℕ} (hn : Odd n) :
    Nat.card (Outer (projSL 3 (GaloisField 2 n))) ∣ 2 * n := by
  have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.pos.ne'
  have h := UnitaryHigher.higher_linear_outer_order_divides_field_gcd_bound
    (k := GaloisField 2 n) (p := 2) (f := n) (n := 3) Nat.prime_two hn.pos (le_refl 3) hcard
  rw [gcd_three_two_pow_sub_one hn, mul_one] at h
  rw [StandardType.ggCard_outer_congr
    (CFSG.RankThree.PartTwo.Sec4.projSLEquivProjectiveSL 3 (GaloisField 2 n))]
  exact h

end CFSG.RankThree.PartTwo.Late
