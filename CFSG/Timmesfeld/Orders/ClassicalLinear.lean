module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagOrder
public import CFSG.ClassicalGroups.UnitaryFlag.OrderSylow
import CFSG.Mathlib.Algebra.Group.Int.Defs
import CFSG.Mathlib.RingTheory.RootsOfUnity.Basic

public section

namespace CFSG.Timmesfeld.ClassicalOrders

open Matrix CFSG.Assembly.LowTwoRank

theorem card_statedProj_statedSL {K : Type} [Field K] [Finite K] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (StatedProj (StatedSL n K)) =
      Nat.card K ^ (n * (n - 1) / 2) * (∏ j ∈ Finset.Icc 2 n, (Nat.card K ^ j - 1)) /
        Nat.gcd n (Nat.card K - 1) := by
  rw [← Nat.card_congr (projectiveSpecialLinearGroupEquivStatedProj n K).toEquiv,
    ← CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq hn,
    (Subgroup.center (SpecialLinearGroup (Fin n) K)).card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity' (⟨0, hn⟩ : Fin n)).toEquiv,
    natCard_rootsOfUnity_eq_gcd, Fintype.card_fin, Nat.gcd_comm,
    Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ (by omega))]

theorem card_statedProj_statedSU {K : Type} [Field K] {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = (p ^ f) ^ 2) (hn : 2 ≤ n) :
    Nat.card (StatedProj (StatedSU n (p ^ f) K)) =
      (p ^ f) ^ (n * (n - 1) / 2) *
        (∏ i ∈ Finset.Icc 2 n, (((p ^ f : ℕ) : ℤ) ^ i - (-1) ^ i).toNat) /
          Nat.gcd n (p ^ f + 1) := by
  have h : CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p f K :=
    ⟨hp, hf, by rw [hK, ← pow_mul, mul_comm]⟩
  obtain ⟨r, ε, hr, hε, rfl⟩ : ∃ r ε, 1 ≤ r ∧ ε ≤ 1 ∧ n = 2 * r + ε :=
    ⟨n / 2, n % 2, by omega, by omega, by omega⟩
  obtain ⟨R, hR⟩ := CFSG.ClassicalGroups.UnitaryFlag.exists_isHypTransport h (r := r) (ε := ε)
  rw [← Nat.card_congr
    (CFSG.ClassicalGroups.UnitaryFlag.hypPSUEquivStatedProj h hR (by omega)).toEquiv]
  obtain ⟨-, -, -, -, -, hSU, hPSU⟩ :=
    CFSG.ClassicalGroups.UnitaryFlag.unitary_order_and_Sylow h hr hε
  rw [hPSU]
  congr 1
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  apply Nat.cast_injective (R := ℤ)
  rw [hSU]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have := arith_twisted_nonneg hq i
  push_cast at this
  exact (Int.toNat_of_nonneg this).symm

theorem card_statedProj_statedSp_of_charTwo {K : Type} [Field K] [Finite K] [CharP K 2]
    (n : ℕ) : Nat.card (StatedProj (StatedSp n K)) =
      Nat.card K ^ (n ^ 2) * ∏ j ∈ Finset.Icc 1 n, (Nat.card K ^ (2 * j) - 1) := by
  have h1 : Nat.card ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K)) = 1 := by
    rw [SectionRank.EvenCover.statedScalars_subgroupOf_statedSp_eq_bot, Subgroup.card_bot]
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K))
  rw [h1, mul_one] at hc
  rw [← hc]
  exact CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp n

end CFSG.Timmesfeld.ClassicalOrders

end

namespace CFSG.Open.StatedAPI

public theorem card_statedProj_statedSL_two_of_odd {F : Type} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) :
    Nat.card (StatedProj (StatedSL 2 F)) = Nat.card F * (Nat.card F ^ 2 - 1) / 2 := by
  rw [CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (by norm_num)]
  have hg : Nat.gcd 2 (Nat.card F - 1) = 2 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, Nat.add_sub_cancel]
    exact Nat.gcd_eq_left (dvd_mul_right 2 k)
  norm_num [hg]

end CFSG.Open.StatedAPI

namespace CFSG.Quasithin.S146zY.FiveOdd
open CFSG.Assembly.LowTwoRank

public theorem card_statedProj_statedSL_three {K : Type} [Field K] [Finite K] :
    Nat.card (StatedProj (StatedSL 3 K)) = Nat.card K ^ 3 *
      ((Nat.card K ^ 2 - 1) * (Nat.card K ^ 3 - 1)) / Nat.gcd 3 (Nat.card K - 1) := by
  rw [CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (by norm_num : 1 ≤ 3),
    show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by norm_num)]

end CFSG.Quasithin.S146zY.FiveOdd

namespace CFSG.GH74.Generic.S1
open Subgroup
open CFSG
open CFSG.Assembly.LowTwoRank

public theorem kl5_card_mul_gcd_psu_three {X : Type} [Group X] {p f : ℕ}
    (hX : StatedClassicalModel X .PSU 3 p f) :
    Nat.card X * Nat.gcd 3 (p ^ f + 1) =
      (p ^ f) ^ 3 * (((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 3 + 1)) := by
  obtain ⟨⟨hp, hf, -⟩, K, _, _, hK, ⟨e⟩⟩ := hX
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  have hq2 : 1 ≤ (p ^ f) ^ 2 := Nat.one_le_pow _ _ hq
  have h2 : ((((p ^ f : ℕ) : ℤ) ^ 2 - (-1) ^ 2)).toNat = (p ^ f) ^ 2 - 1 := by
    rw [show ((p ^ f : ℕ) : ℤ) ^ 2 - (-1) ^ 2 = (((p ^ f) ^ 2 - 1 : ℕ) : ℤ) by
      push_cast [Nat.cast_sub hq2]
      ring, Int.toNat_natCast]
  have h3 : ((((p ^ f : ℕ) : ℤ) ^ 3 - (-1) ^ 3)).toNat = (p ^ f) ^ 3 + 1 := by
    rw [show ((p ^ f : ℕ) : ℤ) ^ 3 - (-1) ^ 3 = (((p ^ f) ^ 3 + 1 : ℕ) : ℤ) by
      push_cast
      ring, Int.toNat_natCast]
  rw [Nat.card_congr e.toEquiv,
    CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSU hp hf hK (by norm_num),
    show 3 * (3 - 1) / 2 = 3 from rfl, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.prod_pair (by norm_num), h2, h3]
  apply Nat.div_mul_cancel
  have hd : p ^ f + 1 ∣ (p ^ f) ^ 3 + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow (p ^ f) 1 (n := 3) (by decide)
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((Nat.gcd_dvd_right 3 _).trans hd) _) _

end CFSG.GH74.Generic.S1

namespace CFSG.Quasithin.S1421.Core3Setup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_psu35 {K : Type} [Field K] (hK : Nat.card K = 5 ^ 2) :
    Nat.card (CFSG.Assembly.LowTwoRank.StatedProj (CFSG.Assembly.LowTwoRank.StatedSU 3 5 K)) =
      126000 := by
  have hK' : Nat.card K = (5 ^ 1) ^ 2 := by rw [hK]; norm_num
  have h := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSU Nat.prime_five le_rfl hK'
    (n := 3) (by norm_num)
  have e : Nat.card (CFSG.Assembly.LowTwoRank.StatedProj
        (CFSG.Assembly.LowTwoRank.StatedSU 3 5 K)) =
      Nat.card (CFSG.Assembly.LowTwoRank.StatedProj
        (CFSG.Assembly.LowTwoRank.StatedSU 3 (5 ^ 1) K)) := rfl
  rw [e, h]
  decide

end CFSG.Quasithin.S1421.Core3Setup

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.L37
open Matrix

public theorem card_psl_three_seven :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 3) (ZMod 7)) = 1876896 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (K := ZMod 7) (n := 3)
    (by norm_num)
  rw [← Nat.card_congr
    (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 3 (ZMod 7)).toEquiv,
    Nat.card_zmod, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.prod_pair (by norm_num)] at h
  rw [h]
  norm_num

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.L37

namespace CFSG.Timmesfeld.ClassicalOrders
open CFSG.Assembly.LowTwoRank

public theorem card_psl_three_mul_gcd {K : Type} [Field K] [Finite K] :
    Nat.card (StatedProj (StatedSL 3 K)) * Nat.gcd 3 (Nat.card K - 1) =
      Nat.card K ^ 3 * ((Nat.card K ^ 2 - 1) * (Nat.card K ^ 3 - 1)) := by
  rw [card_statedProj_statedSL (by norm_num), show 3 * (3 - 1) / 2 = 3 from rfl,
    show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Finset.prod_pair (by norm_num)]
  exact Nat.div_mul_cancel ((((Nat.gcd_dvd_right 3 _).trans
    (Nat.sub_one_dvd_pow_sub_one _ 3)).mul_left _).mul_left _)

end CFSG.Timmesfeld.ClassicalOrders

namespace CFSG.LocalAnalysis.GLTheoremA.Y10GInnLin
open CFSG.Open

public theorem card_statedProj_statedSL_two_of_card_eq_two {E : Type} [Field E] [Finite E]
    (hE : Nat.card E = 2) : Nat.card (StatedProj (StatedSL 2 E)) = 6 := by
  rw [CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (K := E) (n := 2) (by norm_num),
      hE]
  norm_num [Finset.Icc_self]

end CFSG.LocalAnalysis.GLTheoremA.Y10GInnLin
