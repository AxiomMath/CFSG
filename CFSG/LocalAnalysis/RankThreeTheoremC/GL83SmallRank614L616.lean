module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank614ExtDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank614Reduce
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank614Max
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank614L615
public import CFSG.Assembly.QuasithinDefs
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProper
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProperGroups
public import CFSG.LocalAnalysis.ComponentClassification.Helpers
public import CFSG.LocalAnalysis.RankThreeEvenClassification.ComponentCore
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank614Defs
public import CFSG.Quasithin.Background.Basic
public import CFSG.RankThree.GroupTheory.SteinbergBYSectionNineResidual
public import CFSG.RankThree.GroupTheory.SteinbergCEQuaternionDihedral
public import CFSG.RankThree.LocalRank.SelectorCases
public import CFSG.RankThree.PartOne.Assembly
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup

variable {G : Type} [Group G] [Finite G]

local notation "W₃" => Multiplicative (ZMod 3) ≀ᵣ Multiplicative (ZMod 3)

theorem Prop614Pair.not_three_dvd_relIndex (hS : Setting G) (hU0 : FullCoreLocal G)
    (hD2 : TheoremD2 G) {P : Sylow 3 G} {M : Subgroup G} (hsit : SmallRankSituation G 3 P M)
    (hsolv : Group.IsSolvable M) (e : (P : Subgroup G) ≃* W₃) {x z : G}
    (hx : SmallRankPoint P M x) (hz : SmallRankCentral P z) {H S : Subgroup G}
    (h : Prop614Pair M (zpowers x ⊔ zpowers z) H S) :
    ¬ 3 ∣ (zpowers x ⊔ zpowers z).relIndex H := fun h3 =>
  h.not_le (le_of_three_dvd_relIndex hS hU0 hD2 hsit hsolv e hx hz h.isTwoLocal h.le h3)

theorem Prop614Extremal.isMax_self (hS : Setting G) (hU0 : FullCoreLocal G)
    (hD2 : TheoremD2 G) {P : Sylow 3 G} {M : Subgroup G} (hsit : SmallRankSituation G 3 P M)
    (hsolv : Group.IsSolvable M) (e : (P : Subgroup G) ≃* W₃) {x z : G}
    (hx : SmallRankPoint P M x) (hz : SmallRankCentral P z) {H S : Subgroup G}
    (h : Prop614Extremal M (zpowers x ⊔ zpowers z) H S) :
    IsMaxTwoInvariantIn (zpowers x ⊔ zpowers z) H S := by
  obtain ⟨⟨hSHM, hS2, hBS⟩, hSmax⟩ := h.pair.isMax
  refine ⟨⟨hSHM.trans inf_le_left, hS2, hBS⟩, fun R hR hSR => ?_⟩
  by_contra hRS
  have hSltR : S < R := lt_of_le_of_ne hSR (Ne.symm hRS)
  obtain ⟨T, hST, hT⟩ := exists_isMaxTwoInvariantIn_of_le
    (⟨hSHM.trans inf_le_right, hS2, hBS⟩ : IsTwoInvariantIn (zpowers x ⊔ zpowers z) M S)
  have hT1 : T ≠ ⊥ := fun hT1 => h.pair.ne_bot (le_bot_iff.mp (hT1 ▸ hST))
  have hTG := isMax_top_of_isMax hS hU0 hD2 hsit hsolv e hx hz hT hT1
  have hSltT : S < T := by
    refine lt_of_le_of_ne hST fun hST' => hRS ?_
    exact (hTG.2 R ⟨le_top, hR.2.1, hR.2.2⟩ (hST'.symm.le.trans hSR)).trans hST'.symm
  by_cases hH₁M : normalizer (S : Set G) ≤ M
  ·
    have hSltR₁ := fail614_lt_inf_normalizer hR.2.1 hSltR
    exact hSltR₁.ne (hSmax _ ⟨le_inf (inf_le_left.trans hR.1) (inf_le_right.trans hH₁M),
      hR.2.1.to_le inf_le_left, fail614_le_normalizer_inf hR.2.2 hBS⟩ hSltR₁.le).symm
  ·
    exact RankFourTheoremC.PEmpty.false_of_card_lt h ⟨S, h.pair.ne_bot, hS2, rfl⟩ hBS hH₁M
      ⟨le_inf inf_le_right (inf_le_left.trans hT.1.1), hT.1.2.1.to_le inf_le_left,
        fail614_le_normalizer_inf hT.1.2.2 hBS⟩
      (Subgroup.card_lt_of_lt (fail614_lt_inf_normalizer hT.1.2.1 hSltT))

theorem Prop614Extremal.normalizer_le_of_characteristic (hS : Setting G) (hU0 : FullCoreLocal G)
    (hD2 : TheoremD2 G) {P : Sylow 3 G} {M : Subgroup G} (hsit : SmallRankSituation G 3 P M)
    (hsolv : Group.IsSolvable M) (e : (P : Subgroup G) ≃* W₃) {x z : G}
    (hx : SmallRankPoint P M x) (hz : SmallRankCentral P z) {H S : Subgroup G}
    (h : Prop614Extremal M (zpowers x ⊔ zpowers z) H S) {S₀ : Subgroup G} (h1 : S₀ ≤ S)
    (h2 : S₀ ≠ ⊥) (h3 : (S₀.subgroupOf S).Characteristic) :
    normalizer (S₀ : Set G) ≤ M := by
  obtain ⟨⟨hSHM, hS2, hBS⟩, -⟩ := h.pair.isMax
  have hNN := normalizer_le_normalizer_of_characteristic h1 h3
  have hH₁ : IsTwoLocal (normalizer (S₀ : Set G)) := ⟨S₀, h2, hS2.to_le h1, rfl⟩
  obtain ⟨T, hST, hT⟩ := exists_isMaxTwoInvariantIn_of_le
    (⟨hSHM.trans inf_le_right, hS2, hBS⟩ : IsTwoInvariantIn (zpowers x ⊔ zpowers z) M S)
  rcases hST.eq_or_lt with rfl | hSltT
  ·
    obtain ⟨g, hgM, hPg⟩ := exists_conj_le_normalizer_of_isMax hS hU0 hsit hsolv hx hz hT
    have hPM := (sylow_le_of_isCoreMaxLocal hS hsit.mem_sigmaA hsit.isCoreMaxLocal).1
    refine le_of_twentySeven_le_card hS hU0 hD2 hsit hsolv e hH₁ (hPg.trans hNN) ?_
      (P.isPGroup.map _) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact mul_mem (mul_mem hgM (hPM hy)) (inv_mem hgM)
    · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective,
        wreathR_card_eq_eighty_one e]
      norm_num
  ·
    by_contra hH₁M
    exact RankFourTheoremC.PEmpty.false_of_card_lt h hH₁ (hBS.trans hNN) hH₁M
      ⟨le_inf inf_le_right (inf_le_left.trans hT.1.1), hT.1.2.1.to_le inf_le_left,
        fail614_le_normalizer_inf hT.1.2.2 (hBS.trans hNN)⟩
      (Subgroup.card_lt_of_lt ((fail614_lt_inf_normalizer hT.1.2.1 hSltT).trans_le
        (inf_le_inf_left T hNN)))

end CFSG.LocalAnalysis.RankThreeTheoremC
