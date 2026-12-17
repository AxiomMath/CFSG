module

public import CFSG.CharacterTheory.Burnside
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.RankThree.GroupTheory.SteinbergCDCentralQuotientFixed
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
public import CFSG.RankThree.PartTwo.Sec4.Item417Res7ProofTitsCore
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.AGLEmbeddingD2.Wilson.Census424Rest

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4

theorem isSolvable_centralizer_of_isSolvable_normalizer {G : Type*} [Group G] (v : G)
    (h : Group.IsSolvable (Subgroup.normalizer ((Subgroup.zpowers v : Subgroup G) : Set G))) :
    Group.IsSolvable (Subgroup.centralizer ({v} : Set G)) :=
  Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion (ggSix_centralizer_le_normalizer_zpowers v))
    (Subgroup.inclusion_injective _)

theorem isSolvable_perm_three_prod_alt_four :
    Group.IsSolvable (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) := by
  have h3 : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    HardMathSupport.Dickson.I271.isSolvable_of_card_dvd_two_three (a := 1) (b := 1) (by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide)
  have h4' : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
    HardMathSupport.Dickson.I271.isSolvable_of_card_dvd_two_three (a := 3) (b := 1) (by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide)
  have h4 : Group.IsSolvable (alternatingGroup (Fin 4)) :=
    Group.isSolvable_of_isSolvable_injective (f := (alternatingGroup (Fin 4)).subtype)
      (alternatingGroup (Fin 4)).subtype_injective
  infer_instance



theorem isSolvable_centralizer_of_normalizer_equiv {G : Type*} [Group G] (v : G)
    (e : Subgroup.normalizer ((Subgroup.zpowers v : Subgroup G) : Set G) ≃*
      Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) :
    Group.IsSolvable (Subgroup.centralizer ({v} : Set G)) :=
  isSolvable_centralizer_of_isSolvable_normalizer v (by
    have := isSolvable_perm_three_prod_alt_four
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)

end CFSG.AGLEmbeddingD2.Wilson.Census424Rest
