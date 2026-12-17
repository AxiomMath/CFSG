module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15RankTable
import CFSG.Mathlib.Data.Nat.PadicValNat

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

open CFSG.Open

theorem orderOf_cast_eq_one_iff {m r : ℕ} (hm : 1 ≤ m) :
    orderOf (m : ZMod r) = 1 ↔ r ∣ m - 1 := by
  rw [orderOf_eq_one_iff, ← CharP.cast_eq_zero_iff (ZMod r) r (m - 1), Nat.cast_sub hm,
    Nat.cast_one, sub_eq_zero]

theorem eP_eq_one_iff {Q r : ℕ} (hQ : 1 ≤ Q) : eP Q r = 1 ↔ r ∣ Q - 1 :=
  orderOf_cast_eq_one_iff hQ

theorem eM_eq_one_iff {Q r : ℕ} : eM Q r = 1 ↔ r ∣ Q + 1 := by
  unfold eM
  rw [orderOf_eq_one_iff, ← CharP.cast_eq_zero_iff (ZMod r) r (Q + 1), Nat.cast_add, Nat.cast_one,
    neg_eq_iff_add_eq_zero]

theorem eS_eq_one_iff {Q r : ℕ} (hQ : 1 ≤ Q) : eS Q r = 1 ↔ r ∣ Q ^ 2 - 1 := by
  unfold eS
  rw [← Nat.cast_pow]
  exact orderOf_cast_eq_one_iff (Nat.one_le_pow _ _ (by omega))

theorem eS_eq_eP_div_gcd {Q r : ℕ} : eS Q r = eP Q r / Nat.gcd (eP Q r) 2 :=
  orderOf_pow' (Q : ZMod r) two_ne_zero

theorem eP_4_3 : eP 4 3 = 1 :=
  (eP_eq_one_iff (Q := 4) (r := 3) (by norm_num)).mpr (by norm_num)

theorem eM_4_5 : eM 4 5 = 1 :=
  eM_eq_one_iff.mpr (by norm_num)

theorem eM_2_3 : eM 2 3 = 1 :=
  eM_eq_one_iff.mpr (by norm_num)

theorem rkLin_SL6_4_r3_z1 : rkLin 6 true 4 3 1 = 4 := by
  norm_num [rkLin, eP_4_3, padicValNat_three_three, padicValNat_three_six]

end CFSG.LocalAnalysis.RankThreeUC.S15

end

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12
open CFSG.LocalAnalysis.RankThreeUC.S15

public theorem four_le_rkOmPlus_three {m : ℕ} (hm : 4 ≤ m) : 4 ≤ rkOmPlus m 2 3 := by
  have heP : eP 2 3 = 2 := by simpa using eP_two_pow_three 1
  have heS : eS 2 3 = 1 := by simpa using eS_two_pow_three 1
  unfold rkOmPlus
  rw [heP, heS, Nat.div_one]
  split_ifs with h
  · have hodd : Odd m := Nat.not_even_iff_odd.mp fun he => h.2 he.two_dvd
    obtain ⟨k, hk⟩ := hodd
    have hdiv : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
    omega
  · omega

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12
