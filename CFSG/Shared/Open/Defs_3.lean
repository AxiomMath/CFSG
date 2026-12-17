module

public import CFSG.Open.Defs
import CFSG.Mathlib.Algebra.EuclideanDomain.Int
import CFSG.Mathlib.Algebra.Group.Int.Defs
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Data.Nat.Init

namespace CFSG.StandardType.SCFourCover

public theorem ordTwistedA_five_two_pow_le_of_dvd {g n : ℕ} (hn : 1 ≤ n) (hgn : g ∣ n) :
    CFSG.Open.ordTwistedA 5 (2 ^ g) ≤ CFSG.Open.ordTwistedA 5 (2 ^ n) := by
  have h : 2 ^ g ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (Nat.le_of_dvd hn hgn)
  unfold CFSG.Open.ordTwistedA
  exact Nat.div_le_div (Nat.mul_le_mul (Nat.pow_le_pow_left h _)
    (Finset.prod_le_prod fun i _ => toNat_factor_le_plainOrd h i)) (gcd_six_le_twAOrder hn hgn)
    (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'

end CFSG.StandardType.SCFourCover

namespace CFSG.GH74.Generic.BProg.B2.T1G2
open CFSG
open CFSG.Open

public theorem ordTwistedA_three_eq {q : ℕ} (hq : 1 ≤ q) :
    ordTwistedA 3 q = q ^ 6 * ((q ^ 2 - 1) * (q ^ 3 + 1) * (q ^ 4 - 1)) / Nat.gcd 4 (q + 1) := by
  unfold ordTwistedA
  rw [show 3 * (3 + 1) / 2 = 6 by rfl, show Finset.Icc 2 (3 + 1) = {2, 3, 4} by rfl]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [toNat_even hq (by decide), toNat_odd (by decide), toNat_even hq (by decide)]
  simp [mul_assoc]

end CFSG.GH74.Generic.BProg.B2.T1G2

namespace CFSG.GH74.Generic.BProg.B2.T1G2
open CFSG
open CFSG.Open

public theorem ordTwistedA_four_eq {q : ℕ} (hq : 1 ≤ q) :
    ordTwistedA 4 q =
      q ^ 10 * ((q ^ 2 - 1) * (q ^ 3 + 1) * (q ^ 4 - 1) * (q ^ 5 + 1)) / Nat.gcd 5 (q + 1) := by
  unfold ordTwistedA
  rw [show 4 * (4 + 1) / 2 = 10 by rfl, show Finset.Icc 2 (4 + 1) = {2, 3, 4, 5} by rfl]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  rw [toNat_even hq (by decide), toNat_odd (by decide), toNat_even hq (by decide), toNat_odd (by decide)]
  simp [mul_assoc]

end CFSG.GH74.Generic.BProg.B2.T1G2

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open

public theorem uc22p21k_ordTwistedA_two_mul_gcd (q : ℕ) (hq : 1 ≤ q) :
    ordTwistedA 2 q * Nat.gcd 3 (q + 1) = q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
  have hprod : ∏ i ∈ Finset.Icc 2 3, (((q : ℕ) : ℤ) ^ i - (-1) ^ i).toNat =
      (q ^ 2 - 1) * (q ^ 3 + 1) := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by norm_num),
      toNat_even hq even_two,
      toNat_odd (by decide)]
  have hdvd : Nat.gcd 3 (q + 1) ∣ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_left ?_ _) _
    have := Odd.nat_add_dvd_pow_add_pow q 1 (by decide : Odd 3)
    simp only [one_pow] at this
    exact (Nat.gcd_dvd_right 3 _).trans this
  unfold ordTwistedA
  rw [show 2 * (2 + 1) / 2 = 3 from rfl, show (2 + 1 : ℕ) = 3 from rfl]
  rw [hprod]
  exact Nat.div_mul_cancel hdvd

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem pow_dvd_ordD (n q : ℕ) : q ^ (n * (n - 1)) ∣ ordD n q := by
  unfold ordD
  rw [mul_assoc]
  refine dvd_mul_div_of_dvd ?_
  exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)

end CFSG.AGLEmbedding

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem pow_dvd_ordTwistedD (n q : ℕ) : q ^ (n * (n - 1)) ∣ ordTwistedD n q := by
  unfold ordTwistedD
  rw [mul_assoc]
  refine dvd_mul_div_of_dvd ?_
  exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)

end CFSG.AGLEmbedding

namespace CFSG.EvenSmallLie.CatalogOrders
open CFSG.Open

public theorem pow_dvd_ordE7 (q : ℕ) : q ^ 63 ∣ ordE7 q := by
  unfold ordE7
  simp only [mul_assoc]
  refine dvd_mul_div_of_dvd ((Nat.gcd_dvd_right _ _).trans ?_)
  exact ((((((LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.pred_dvd_sq_sub_one q).mul_left _).mul_left _).mul_left _).mul_left _).mul_left
    _).mul_left _

end CFSG.EvenSmallLie.CatalogOrders

namespace CFSG.EvenSmallLie.CatalogOrders
open CFSG.Open

public theorem pow_dvd_ordE6 (q : ℕ) : q ^ 36 ∣ ordE6 q := by
  unfold ordE6
  simp only [mul_assoc]
  refine dvd_mul_div_of_dvd ((Nat.gcd_dvd_right _ _).trans ?_)
  exact (((((LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.pred_dvd_sq_sub_one q).mul_left _).mul_left _).mul_left _).mul_left _).mul_left _

end CFSG.EvenSmallLie.CatalogOrders

namespace CFSG.LargeExtraspecial.S12Insp4
open CFSG.Open

public theorem _root_.CFSG.StandardType.ggoPowDvdOrdTwistedE6 (q : ℕ) : q ^ 36 ∣ ordTwistedE6 q := by
  unfold ordTwistedE6
  simp only [mul_assoc]
  refine pow_dvd_mul_div (Dvd.dvd.mul_left (dvd_mul_of_dvd_left
    ((Nat.gcd_dvd_right _ _).trans ?_) _) _)
  simpa using Odd.nat_add_dvd_pow_add_pow q 1 (by decide : Odd 9)

end CFSG.LargeExtraspecial.S12Insp4
