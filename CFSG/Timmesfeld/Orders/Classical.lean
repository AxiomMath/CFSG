module

public import CFSG.Timmesfeld.Orders.ClassicalLinear
public import CFSG.Timmesfeld.Orders.ClassicalOmega
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Shared.Mathlib.Algebra.Group.Nat.Defs_9
import CFSG.Shared.Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace CFSG.Timmesfeld

open CFSG.Assembly.LowTwoRank CFSG.Open CFSG.Timmesfeld.ClassicalOrders

namespace ClassicalOrders

end ClassicalOrders

theorem card_statedClassicalModel_two {G : Type} [Group G] {t : StatedLieTag} {n f : ℕ}
    (h : StatedClassicalModel G t n 2 f) :
    (t = .PSL → Nat.card G = ordA (n - 1) (2 ^ f)) ∧
    (t = .PSU → Nat.card G = ordTwistedA (n - 1) (2 ^ f)) ∧
    (t = .PSp → Nat.card G = ordBC n (2 ^ f)) ∧
    (t = .POmegaPlus → Nat.card G = ordD n (2 ^ f)) ∧
    (t = .POmegaMinus → Nat.card G = ordTwistedD n (2 ^ f)) := by
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩ <;> subst ht
  · obtain ⟨⟨-, hf, hn, -, -⟩, K, _, _, hK, ⟨e⟩⟩ := h
    rw [Nat.card_congr e.toEquiv, card_statedProj_statedSL (by omega), hK, ordA,
      Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm (n - 1) n]
  · obtain ⟨⟨-, hf, hn, -⟩, K, _, _, hK, ⟨e⟩⟩ := h
    rw [Nat.card_congr e.toEquiv, card_statedProj_statedSU Nat.prime_two hf hK (by omega),
      ordTwistedA, Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm (n - 1) n]
  · obtain ⟨⟨-, hf, hn, -⟩, K, _, _, hK, ⟨e⟩⟩ := h
    have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 :=
      Nat.coprime_two_left.mpr (by simpa using odd_pow_sub_one_two_pow hf (j := 1) le_rfl)
    rw [Nat.card_congr e.toEquiv, card_statedProj_statedSp_of_charTwo, hK, ordBC, hgcd,
      Nat.div_one, sq]
  · obtain ⟨⟨-, hf, hn⟩, K, _, _, hK, ⟨e⟩⟩ := h
    have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    have hz := card_statedProj_statedOmega_quadPlus (K := K) hn
    rw [Nat.card_congr e.toEquiv, ordD, gcd_four_eq_one (odd_pow_sub_one_two_pow hf (by omega)),
      Nat.div_one]
    apply Nat.cast_injective (R := ℤ)
    rw [hz, hK]
    have hq : 1 ≤ (2 ^ f) ^ n := Nat.one_le_pow _ _ (by positivity)
    push_cast [hq, cast_prod_pow_sub_one (Nat.one_le_pow f 2 (by norm_num))]
    rfl
  · obtain ⟨⟨-, hf, hn⟩, K, _, _, hK, b, c, hirr, ⟨e⟩⟩ := h
    have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    have hz := card_statedProj_statedOmega_quadMinus (K := K) hn hirr
    rw [Nat.card_congr e.toEquiv, ordTwistedD,
      gcd_four_eq_one (LocalAnalysis.GLTheoremA.CatDistinct.odd_pow_two_pow_add_one hf (by omega)), Nat.div_one]
    apply Nat.cast_injective (R := ℤ)
    rw [hz, hK]
    push_cast [cast_prod_pow_sub_one (Nat.one_le_pow f 2 (by norm_num))]
    rfl

end CFSG.Timmesfeld

end

namespace CFSG.RankThree.PartOne.KFU
open CFSG.Open
open CFSG.Timmesfeld.ClassicalOrders

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecB.ordA_one_two_pow_eq {f : ℕ} (hf : 1 ≤ f) :
    ordA 1 (2 ^ f) = 2 ^ f * ((2 ^ f) ^ 2 - 1) := by
  have hg : Nat.gcd 2 (2 ^ f - 1) = 1 :=
    Nat.coprime_two_left.mpr (by simpa using odd_pow_sub_one_two_pow hf (j := 1) le_rfl)
  have h1 : Finset.Icc 2 (1 + 1) = {2} := by decide
  simp only [ordA, h1, Finset.prod_singleton, hg, Nat.div_one, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, pow_one]

end CFSG.RankThree.PartOne.KFU

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F09

public theorem n924_card_psl2 {Y : Type} [Group Y] {m : ℕ}
    (h : CFSG.Assembly.LowTwoRank.StatedClassicalModel Y .PSL 2 2 m) :
    Nat.card Y = 2 ^ m * ((2 ^ m) ^ 2 - 1) := by
  have hf : 1 ≤ m := h.1.2.1
  have h1 := (CFSG.Timmesfeld.card_statedClassicalModel_two h).1 rfl
  have hodd : Odd (2 ^ m - 1) := by
    simpa using odd_pow_sub_one_two_pow hf (j := 1) le_rfl
  have hgcd : Nat.gcd 2 (2 ^ m - 1) = 1 := Nat.coprime_two_left.mpr hodd
  rw [h1]
  unfold CFSG.Open.ordA
  norm_num [Finset.Icc_self, hgcd]

end CFSG.LocalAnalysis.UniquenessCase.UC22.F09

namespace CFSG.ComponentClassification.SolMax.FiveCat

public theorem card_U3_4 {S : Type} [Group S] (h : Blueprint.LieModel S .PSU 3 2 2) :
    Nat.card S = 62400 :=
  ((CFSG.Timmesfeld.card_statedClassicalModel_two
    (Blueprint.LieModel.statedClassicalModel_of_ne_zero (by norm_num) h)).2.1 rfl).trans (by decide)

end CFSG.ComponentClassification.SolMax.FiveCat

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S58
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG.Assembly.LowTwoRank (StatedClassicalModel)

end CFSG.RankThree.PartTwo.Sec21.FF81.S58
