module

public import CFSG.GroupTheory.ABGLocalTools.PStabilityChief
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9.R920OddChain
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.RankThreeUC.Basic

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.RankThreeUC (uniqueSet)
open CFSG.ABGLocalTools (IsChiefFactorUnder IsSylowOf)

variable {G : Type} [Group G] [Finite G]

theorem false_of_chief_factor_two {H S Y U W M : Subgroup G} (hSH : IsSylowOf 2 S H) (hUH : U ≤ H)
    (hSY : S ≤ Y) (hSM : S ≤ M) (hUW : IsChiefFactorUnder 2 Y U W) (hUM : U ⊓ M ≤ W) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSU : IsSylowOf 2 (S ⊓ U) U := by
    have hSyl : IsSylowOf 2 S (S ⊔ U) := hSH.of_le le_sup_left (sup_le hSH.le hUH)
    exact hSyl.inf_of_le_normalizer le_sup_right
      (sup_le (hSY.trans hUW.2.1) Subgroup.le_normalizer)
  have hle : S ⊓ U ≤ W :=
    (le_inf inf_le_right (inf_le_left.trans hSM)).trans hUM
  have hUnor : U ≤ normalizer (W : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro u hu w hw
    exact hUW.2.2.2.1 u hu w hw
  have hWn : (W.subgroupOf U).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hUW.1.le).mpr hUnor
  have hP : IsPGroup 2 (↥U ⧸ W.subgroupOf U) := by
    intro g
    refine ⟨1, ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := W.subgroupOf U) g
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_subgroupOf.mpr
      (by simpa using (hUW.2.2.2.2.2.1 (x : G) x.2))
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp hP
  have hWidx : (W.subgroupOf U).index = 2 ^ k := by
    rw [Subgroup.index_eq_card, hk]
  have hdvd : (W.subgroupOf U).index ∣ ((S ⊓ U).subgroupOf U).index :=
    Subgroup.index_dvd_of_le fun _ hx => hle hx
  have hodd : ¬ 2 ∣ ((S ⊓ U).subgroupOf U).index :=
    (CFSG.ABGLocalTools.isSylowOf_iff.mp hSU).2.2
  have hk0 : k = 0 := by
    by_contra hk0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact hodd (dvd_trans (hWidx ▸ dvd_pow_self 2 (Nat.succ_ne_zero j)) hdvd)
  have hWtop : W.subgroupOf U = ⊤ :=
    (Subgroup.index_eq_one).mp (by rw [hWidx, hk0, pow_zero])
  exact absurd (le_antisymm (Subgroup.subgroupOf_eq_top.mp hWtop) hUW.1.le)
    (ne_of_gt hUW.1)

theorem false_of_chief_factor_seven {M Y U W A : Subgroup G} (hM : rankThreeIsMaxTwoLocal M)
    (hAY : A ≤ Y) (hA7 : Nat.card A = 7) (hAu : A ∈ uniqueSet M)
    (hUW : IsChiefFactorUnder 7 Y U W) (hUM : U ⊓ M ≤ W) : False := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hApg : IsPGroup 7 ↥A := IsPGroup.of_card (n := 1) (by rw [hA7]; norm_num)
  obtain ⟨P, hPsyl, hAP⟩ := sylowOf_ge le_sup_right hApg
  have hPM : P ≤ M :=
    PartOne.Section8.k891hrank_le_of_mem_uniqueSet_of_isPGroup
      hM hAu hAP hPsyl.isPGroup
  have hPU : IsSylowOf 7 (P ⊓ U) U :=
    hPsyl.inf_of_le_normalizer le_sup_left
      (sup_le Subgroup.le_normalizer (hAY.trans hUW.2.1))
  have hle : P ⊓ U ≤ W :=
    (le_inf inf_le_right (inf_le_left.trans hPM)).trans hUM
  have hUnor : U ≤ normalizer (W : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro u hu w hw
    exact hUW.2.2.2.1 u hu w hw
  have hWn : (W.subgroupOf U).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hUW.1.le).mpr hUnor
  have hPquot : IsPGroup 7 (↥U ⧸ W.subgroupOf U) := by
    intro g
    refine ⟨1, ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := W.subgroupOf U) g
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_subgroupOf.mpr
      (by simpa using (hUW.2.2.2.2.2.1 (x : G) x.2))
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 7)).mp hPquot
  have hWidx : (W.subgroupOf U).index = 7 ^ k := by
    rw [Subgroup.index_eq_card, hk]
  have hdvd : (W.subgroupOf U).index ∣ ((P ⊓ U).subgroupOf U).index :=
    Subgroup.index_dvd_of_le fun _ hx => hle hx
  have hodd : ¬ 7 ∣ ((P ⊓ U).subgroupOf U).index :=
    (CFSG.ABGLocalTools.isSylowOf_iff.mp hPU).2.2
  have hk0 : k = 0 := by
    by_contra hk0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact hodd (dvd_trans (hWidx ▸ dvd_pow_self 7 (Nat.succ_ne_zero j)) hdvd)
  have hWtop : W.subgroupOf U = ⊤ :=
    (Subgroup.index_eq_one).mp (by rw [hWidx, hk0, pow_zero])
  exact absurd (le_antisymm (Subgroup.subgroupOf_eq_top.mp hWtop) hUW.1.le)
    (ne_of_gt hUW.1)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
