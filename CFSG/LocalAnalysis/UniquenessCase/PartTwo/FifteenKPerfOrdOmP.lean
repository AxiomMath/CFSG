module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.Timmesfeld.Orders.ClassicalOmega
public import CFSG.ClassicalGroups.Orthogonal.Simple
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Order.Hom.PowersetCard

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open

private theorem s15k_pord_omp_scalars_eq_bot {K : Type} [Field K] (hK : Nat.card K = 2)
    (ι : Type) [Fintype ι] [DecidableEq ι] : StatedScalars ι K = ⊥ := by
  have : Subsingleton Kˣ := subsingleton_units_of_natCard_eq_two hK
  rw [eq_bot_iff]
  rintro _ ⟨c, rfl⟩
  rw [Subsingleton.elim c 1, map_one]
  exact Subgroup.one_mem _

private theorem s15k_pord_omp_card_statedProj {K : Type} [Field K] (hK : Nat.card K = 2)
    {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι K)) :
    Nat.card (StatedProj H) = Nat.card H := by
  have hbot : (StatedScalars ι K).subgroupOf H = ⊥ := by
    rw [s15k_pord_omp_scalars_eq_bot hK, Subgroup.bot_subgroupOf]
  change Nat.card (H ⧸ (StatedScalars ι K).subgroupOf H) = Nat.card H
  rw [hbot]
  exact Nat.card_congr (QuotientGroup.quotientBot).toEquiv

theorem s15k_pord_omega_plus {X : Type} [Group X] {n : ℕ} (hn : 6 ≤ n)
    (h : IsOmegaPlus X n 1) :
    (n = 6 → Nat.card X = 20160) ∧ (8 ≤ n → 2 ^ 7 ∣ Nat.card X) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  have hK2 : Nat.card K = 2 := by simpa using hK
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' (f := 1) hK
  have hm3 : 3 ≤ n / 2 := by omega
  have hcardX : Nat.card X = Nat.card ↥(StatedOmega (StatedQuadPlus (n / 2) K)) := by
    rw [Nat.card_congr e.toEquiv]
    exact s15k_pord_omp_card_statedProj hK2 _
  have horder : (Nat.card X : ℤ) = (2 : ℤ) ^ ((n / 2) * (n / 2 - 1)) *
      ((2 : ℤ) ^ (n / 2) - 1) *
      ∏ i ∈ Finset.Icc 1 (n / 2 - 1), ((2 : ℤ) ^ (2 * i) - 1) := by
    rw [hcardX, RankThree.GF2n.Stroth80.endgJ_card_plus (m := n / 2) hm3, hK2]
    norm_num
  constructor
  · intro hn6
    have hd : n / 2 = 3 := by omega
    have h6 : (Nat.card X : ℤ) = 20160 := by
      rw [horder, hd]
      norm_num [Finset.prod_Icc_succ_top]
    exact_mod_cast h6
  · intro hn8
    have hdvd : ((2 ^ 7 : ℕ) : ℤ) ∣ (Nat.card X : ℤ) := by
      rw [horder]
      push_cast
      have hd4 : 4 ≤ n / 2 := by omega
      have hge : 7 ≤ (n / 2) * (n / 2 - 1) :=
        le_trans (by norm_num) (Nat.mul_le_mul hd4 (by omega : 3 ≤ n / 2 - 1))
      have hA : (2 : ℤ) ^ 7 ∣ (2 : ℤ) ^ ((n / 2) * (n / 2 - 1)) :=
        pow_dvd_pow (2 : ℤ) hge
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hA _) _
    exact Int.natCast_dvd_natCast.mp hdvd

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
