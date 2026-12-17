module

public import CFSG.LocalAnalysis.AGLEmbedding.WeakBlockStructure
public import CFSG.LocalAnalysis.AGLEmbedding.AscTenThreeModule
public import CFSG.LocalAnalysis.AGLEmbedding.AscEightSix
public import CFSG.LocalAnalysis.RankThreeTheoremC.D2LocalCGT3
public import CFSG.Quasithin.Background.B2Factorization
import CFSG.Shared.LocalAnalysis.QuasithinUnique.CharTwoTransport

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.AGLEmbedding
open CFSG.RankThreeCoreUniqueness.Helpers

variable {G : Type} [Group G] [Finite G] {X S L : Subgroup G}

theorem asc81bHyp_sup (hA : Asc81bHyp X S) (hL : IsTwoPrimeComponent X L)
    (hSL : S ≤ Subgroup.normalizer (L : Set G)) : Asc81bHyp (L ⊔ S) S :=
  ⟨⟨le_sup_right, hA.twoRadical.2.1, Asc81bHyp.twoCore_eq_pCoreOf_normalizer_sup hA hL hSL⟩,
    CGT.PushingUpLit.BHS.two_two_core hA.charTwo (hA.twoCore_le.trans le_sup_right)
      (sup_le hL.le hA.twoRadical.1),
    Asc81bHyp.cgsIn_eq_of_le hA (sup_le hL.le hA.twoRadical.1)⟩

omit [Finite G] in
theorem isKGroup_sup (hX : CFSG.Open.IsKGroup ↥X) (hA : Asc81bHyp X S)
    (hL : IsTwoPrimeComponent X L) : CFSG.Open.IsKGroup ↥(L ⊔ S) :=
  AscEightFour.isKGroup_mono hX (sup_le hL.le hA.twoRadical.1)

section EightSix


theorem le_normalizer_of_isWeakSBlock (hX : CFSG.Open.IsKGroup ↥X) (hA : Asc81bHyp X S)
    (hL : IsWeakSBlock X S L) : S ≤ Subgroup.normalizer (L : Set G) :=
  hL.toIsTwoPrimeComponent.le_normalizer
    (CFSG.AGLEmbedding.asc81bEightSix_of_tenThree CFSG.LocalAnalysis.RankThreeTheoremC.bhsLocalCStar_proved G X S hX hA
      _ hL.component) hA.twoRadical.1

end EightSix

section EightSeven

variable (hA : Asc81bHyp X S) (hL : IsWeakSBlock X S L) (hSL : S ≤ Subgroup.normalizer (L : Set G))

include hA hL hSL

theorem twoCore_sup_le : pCoreOf 2 (L ⊔ S) ≤ S :=
  (asc81bHyp_sup hA hL.toIsTwoPrimeComponent hSL).twoCore_le

theorem omegaOneCenterOf_le_blockV : omegaOneCenterOf S ≤ blockV S L :=
  AscTenThree.omegaOneCenterOf_le_V (asc81bHyp_sup hA hL.toIsTwoPrimeComponent hSL)

theorem inf_centralizer_blockV_le_normalizer :
    (L ⊔ S) ⊓ Subgroup.centralizer (blockV S L : Set G) ≤ Subgroup.normalizer (S : Set G) :=
  AscTenThree.inf_centralizer_V_le_normalizer (asc81bHyp_sup hA hL.toIsTwoPrimeComponent hSL)

theorem inf_centralizer_blockV_le_twoCore :
    S ⊓ Subgroup.centralizer (blockV S L : Set G) ≤ pCoreOf 2 (L ⊔ S) :=
  AscTenThree.inf_centralizer_V_le_twoCore (asc81bHyp_sup hA hL.toIsTwoPrimeComponent hSL)

theorem not_le_centralizer_blockV : ¬ L ≤ Subgroup.centralizer (blockV S L : Set G) := fun h =>
  hL.not_le_normalizer fun _ hl =>
    inf_centralizer_blockV_le_normalizer hA hL hSL ⟨Subgroup.mem_sup_left hl, h hl⟩

theorem thompsonJ_ne : thompsonJ S ≠ thompsonJ (pCoreOf 2 (L ⊔ S)) := by
  intro hJ
  have hA' := asc81bHyp_sup hA hL.toIsTwoPrimeComponent hSL
  have hS2 : IsPGroup 2 S := hA.twoRadical.isPGroup
  have hJne : thompsonJ S ≠ ⊥ := by
    obtain ⟨B, hB⟩ := exists_isMaxElemAbelian S
    intro hbot
    have hBb : B = ⊥ := le_bot_iff.mp (hbot ▸ B6.le_thompsonJ hB)
    have h1 := hB.2.2 (omegaOneCenterOf S) (CFSG.QuasithinUnique.Setup.omegaOneCenterOf_le S)
      (RankThree.PartTwo.Sec15.SimsBaumann.sbred_isElemAbelian S)
    rw [hBb, Subgroup.card_bot] at h1
    exact CFSG.QuasithinUnique.Setup.omegaOneCenterOf_ne_bot hS2 hA.twoRadical.2.1
      (Subgroup.eq_bot_of_card_le _ h1)
  have hJchar : ((thompsonJ S).subgroupOf S).Characteristic :=
    CFSG.QuasithinUnique.Setup.characteristic_thompsonJ S
  have hle : (L ⊔ S) ⊓ Subgroup.normalizer (thompsonJ S : Set G) ≤ cgsIn (L ⊔ S) S :=
    le_iSup_of_le (thompsonJ S) (le_iSup_of_le (B6.thompsonJ_le S)
      (le_iSup_of_le hJne (le_iSup_of_le hJchar le_rfl)))
  rw [hA'.cgs] at hle
  apply hL.not_le_normalizer
  intro l hl
  have hlQ : l ∈ Subgroup.normalizer (pCoreOf 2 (L ⊔ S) : Set G) :=
    localGroup_le_normalizer_pCoreOf 2 (L ⊔ S) (Subgroup.mem_sup_left hl)
  have hlJ : l ∈ Subgroup.normalizer (thompsonJ (pCoreOf 2 (L ⊔ S)) : Set G) :=
    CFSG.Quasithin.normalizer_le_normalizer_thompsonJ _ hlQ
  rw [← hJ] at hlJ
  exact (hle ⟨Subgroup.mem_sup_left hl, hlJ⟩).2

theorem exists_isMaxElemAbelian_not_le :
    ∃ A : Subgroup G, IsMaxElemAbelian S A ∧ ¬ A ≤ pCoreOf 2 (L ⊔ S) := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hJQ : thompsonJ S ≤ pCoreOf 2 (L ⊔ S) := by
    unfold thompsonJ
    exact iSup₂_le fun A hA' => h A hA'
  exact thompsonJ_ne hA hL hSL (thompsonJ_eq_of_le hJQ (twoCore_sup_le hA hL hSL))

theorem not_le_centralizer_blockV_of_not_le {A : Subgroup G} (hAS : A ≤ S)
    (hAQ : ¬ A ≤ pCoreOf 2 (L ⊔ S)) : ¬ A ≤ Subgroup.centralizer (blockV S L : Set G) :=
  fun h => hAQ fun _ ha => inf_centralizer_blockV_le_twoCore hA hL hSL ⟨hAS ha, h ha⟩

theorem blockV_le : blockV S L ≤ S :=
  (CFSG.QuasithinUnique.Setup.omegaOneCenterOf_le _).trans (twoCore_sup_le hA hL hSL)

theorem isFFModule_autOn_blockV :
    @IsFFModule ↥(blockV S L)
      (commGroupOfElemAbelian (RankThree.PartTwo.Sec15.SimsBaumann.sbred_isElemAbelian _))
      (autOn (L ⊔ S) (blockV S L)) := by
  obtain ⟨A, hAmax, hAQ⟩ := exists_isMaxElemAbelian_not_le hA hL hSL
  exact isFFModule_autOn (RankThree.PartTwo.Sec15.SimsBaumann.sbred_isElemAbelian _)
    (blockV_le hA hL hSL) (AscTenThree.le_normalizer_omegaOneCenterOf_twoCore (L ⊔ S))
    (hAmax.1.trans le_sup_right) hAmax
    (not_le_centralizer_blockV_of_not_le hA hL hSL hAmax.1 hAQ)

end EightSeven

end CFSG.HardMathSupport.Cooperstein.Coordinator
