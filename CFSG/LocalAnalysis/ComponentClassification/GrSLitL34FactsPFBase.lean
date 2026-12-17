module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafAlt
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

public section

namespace CFSG.ComponentClassification.GrSLit.L34PF

open CFSG Subgroup

theorem pRank_two_eq_zero_of_eq_bot {Y : Type*} [Group Y] {F : Subgroup Y} (h : F = ⊥) :
    pRank 2 ↥F = 0 := by
  subst h
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro r ⟨A, -, hA⟩
  have : Finite ↥(⊥ : Subgroup Y) := inferInstance
  have h1 : Nat.card A ≤ 1 :=
    (Subgroup.card_le_card_group A).trans (le_of_eq Subgroup.card_bot)
  rw [hA] at h1
  by_contra hr
  have : 1 < 2 ^ r := Nat.one_lt_two_pow (by omega)
  omega

theorem dvd_card_of_isL34Type {P : Type} [Group P] [Finite P]
    (h : IsL34Type (P ⧸ Open.fusionZStar P)) : 20160 ∣ Nat.card P := by
  rw [← CatLeaf.card_of_isL34Type h]
  exact Subgroup.card_quotient_dvd_card _

theorem pRank_fusionZStar_eq_zero_of_simple {P : Type} [Group P]
    [Finite P] [IsSimpleGroup P] (hna : ∃ a b : P, a * b ≠ b * a)
    (h : IsL34Type (P ⧸ Open.fusionZStar P)) : pRank 2 ↥(Open.fusionZStar P) = 0 :=
  pRank_two_eq_zero_of_eq_bot (fusionZStar_eq_bot_of_simple hna
    ((show 2 ∣ 20160 by norm_num).trans (dvd_card_of_isL34Type h)))

theorem eq_top_of_isPComponent_of_simple {X : Type*} [Group X] [IsSimpleGroup X]
    {P : Subgroup X} (hP : IsPComponent 2 P) : P = ⊤ := by
  obtain ⟨K, hK, hsub, hmap, -⟩ := hP
  rcases Subgroup.IsSubnormal.eq_bot_or_top_of_isSimpleGroup inferInstance hsub with h | h
  · exfalso
    rw [h, Subgroup.map_bot] at hmap
    subst hmap
    obtain ⟨-, hs, -⟩ := hK.1
    have : Subsingleton (↥(⊥ : Subgroup (X ⧸ pPrimeCore 2 X)) ⧸
        center ↥(⊥ : Subgroup (X ⧸ pPrimeCore 2 X))) := Quotient.instSubsingletonQuotient _
    exact not_nontrivial_iff_subsingleton.mpr this hs.toNontrivial
  · exact h

theorem pRank_fusionZStar_eq_zero_of_simple' {P : Type} [Group P]
    [Finite P] [IsSimpleGroup P] (h : IsL34Type (P ⧸ Open.fusionZStar P)) :
    pRank 2 ↥(Open.fusionZStar P) = 0 :=
  pRank_fusionZStar_eq_zero_of_simple
    (exists_ne_comm_of_simple ((show 4 ∣ 20160 by norm_num).trans
      (dvd_card_of_isL34Type h))) h

end CFSG.ComponentClassification.GrSLit.L34PF
