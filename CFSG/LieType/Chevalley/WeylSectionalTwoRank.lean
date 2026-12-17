module

public import CFSG.LieType.Chevalley.SectionalTwoRankMonomial
public import CFSG.RankThree.Chevalley.EWeylLengthPolynomials
public import CFSG.Monster.B.Geometry.F4Weyl
public import CFSG.RankThree.Chevalley.SteinbergBID4RegularCentralizer

public section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley CFSG.GH74

theorem card_weylGroup_D4_le :
    Nat.card (WeylGroup Tag.D4) ≤ 192 := by
  classical
  have : Fintype (WeylGroup Tag.D4) := Fintype.ofFinite _
  choose e he hw using CFSG.RankThree.Chevalley.exists_mem_d4WeylTab
  have hinj : Function.Injective e := fun w w' h =>
    ext_single fun i => by rw [hw w i, hw w' i, h]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
  calc (Finset.univ.image e).card ≤ CFSG.RankThree.Chevalley.d4WeylTab.toFinset.card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
          exact List.mem_toFinset.2 (he w)
    _ ≤ CFSG.RankThree.Chevalley.d4WeylTab.length := List.toFinset_card_le _
    _ = 192 := by decide +kernel

theorem sectionalTwoRankLE_weylGroup_D4 :
    SectionalTwoRankLE (WeylGroup Tag.D4) 7 :=
  sectionalTwoRankLE_of_not_two_pow_dvd fun h => by
    have h1 := Nat.le_of_dvd Nat.card_pos h
    have h2 := card_weylGroup_D4_le
    norm_num at h1
    omega

theorem sectionalTwoRankLE_weylGroup_F4 :
    SectionalTwoRankLE (WeylGroup .F4) 7 :=
  sectionalTwoRankLE_of_not_two_pow_dvd (by
    rw [CFSG.Monster.B.Geometry.card_f4WeylGroup]
    norm_num)

theorem sectionalTwoRankLE_weylGroup_E6 :
    SectionalTwoRankLE (WeylGroup .E6) 7 :=
  sectionalTwoRankLE_of_not_two_pow_dvd (by
    rw [HardMathSupport.Timmesfeld.Tables.T1b.card_weylGroup_E6]
    norm_num)

theorem sectionalTwoRankLE_weylGroup_E7 :
    SectionalTwoRankLE (WeylGroup .E7) 10 :=
  sectionalTwoRankLE_of_not_two_pow_dvd (by
    rw [StandardType.NoOffExc.card_weyl_E7]
    norm_num)

end CFSG.LieType.Chevalley

end
