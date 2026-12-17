module

public import CFSG.HardMathSupport.Solomon.LocalBalance.PartIInputs2
import CFSG.HardMathSupport.Timmesfeld.Tables.Census.L2Rank
import CFSG.LocalAnalysis.GLTheoremA.PartI.ExcBridge

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.HardMathSupport.Timmesfeld.Tables.Census
variable {G : Type} [Group G] [Finite G]

public theorem i113_card_le_three_of_isL2 {L : Subgroup G} (hL2 : IsLTwoOddPow (barOf 3 L))
    {W : Subgroup G} (hWL : W ≤ L) (hW : IsElemAbelian 3 W) : Nat.card W ≤ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hL2' : IsL2TwoPowOdd (barOf 3 L) := isL2TwoPowOdd_of_isLTwoOddPow hL2
  obtain ⟨k, hk⟩ := RankThreeUC.S15.two_le_pRank_centralizer_aux_card_pow Nat.prime_three hW
  have hWsub : Nat.card ↥(W.subgroupOf L) = 3 ^ k := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWL).toEquiv, hk]
  have hcop : Nat.Coprime 3 (Nat.card ↥(GLAPPrimeCore 3 ↥L)) := CFSG.pPrimeCore_coprime_card
  have hdisj : Disjoint (W.subgroupOf L) (GLAPPrimeCore 3 ↥L) := by
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hWsub]
    exact Nat.Coprime.pow_left k hcop
  let f : ↥L →* barOf 3 L := QuotientGroup.mk' (GLAPPrimeCore 3 ↥L)
  let g : ↥W →* barOf 3 L := f.comp (Subgroup.inclusion hWL)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_one]
    intro w hw
    have hmem : (Subgroup.inclusion hWL w : ↥L) ∈ GLAPPrimeCore 3 ↥L :=
      (QuotientGroup.eq_one_iff _).1 hw
    have hmemW : (Subgroup.inclusion hWL w : ↥L) ∈ W.subgroupOf L :=
      Subgroup.mem_subgroupOf.2 w.2
    have hinf : W.subgroupOf L ⊓ GLAPPrimeCore 3 ↥L = ⊥ := disjoint_iff.1 hdisj
    have h1 : (Subgroup.inclusion hWL w : ↥L) = 1 := by
      have hmem' : (Subgroup.inclusion hWL w : ↥L) ∈ W.subgroupOf L ⊓ GLAPPrimeCore 3 ↥L := ⟨hmemW, hmem⟩
      rw [hinf] at hmem'
      exact Subgroup.mem_bot.1 hmem'
    exact Subtype.ext (by simpa using congrArg Subtype.val h1)
  have hpR : CFSG.Open.pRank 3 (⊤ : Subgroup (barOf 3 L)) ≤ 1 :=
    pRank_three_le_one_of_isL2TwoPowOdd hL2'
  have hcomm : ∀ a b : ↥W, a * b = b * a := fun a b => Subtype.ext (RankThreeUC.S15.tiPair_comm hW a.2 b.2)
  have hpow : ∀ a : ↥W, a ^ 3 = 1 := fun a => Subtype.ext (by simpa using hW.2 a a.2)
  have hk1 : k ≤ CFSG.Open.pRank 3 (⊤ : Subgroup (barOf 3 L)) :=
    CFSG.SectionRank.le_pRank_of_injective (by norm_num) hcomm hpow hk g hg le_top
  calc Nat.card W = 3 ^ k := hk
    _ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (hk1.trans hpR)
    _ = 3 := by norm_num

end CFSG.LocalAnalysis.GLTheoremA
