module

public import CFSG.LocalAnalysis.SeitzReduction.RankOneCatSL2Small
public import CFSG.LocalAnalysis.SeitzReduction.LinearPilotCatEvenOuterPSL
public import CFSG.LocalAnalysis.SeitzReduction.RankOneU3StarCat
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.LieType.Simplicity.Classical

public section

namespace CFSG.SeitzReduction.RankOne

open CFSG Subgroup CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.ComponentClassification.CatLeaf (GLS3OddLieAutComponentsInput)

@[expose] def SL2NotOddLieInputAt (n : ℕ) : Prop :=
  ∀ (X : Type) [Group X], LieModel X .PSL 2 2 n → ¬ OddLieType X

section G2Three


theorem card_lt_of_isPGroup_mulAut_G2_three {J : Type} [Group J] [Finite J]
    (hs : IsSimpleGroup J) (hna : ∃ a b : J, a * b ≠ b * a) (hM : LieModel J .G2 0 3 1)
    {P : Subgroup (MulAut J)} (hP : IsPGroup 2 P) : Nat.card P < 2 * (2 ^ 3) ^ 4 := by
  have hZ : center J = ⊥ := sd_center_eq_bot_of_simple hs hna
  have hcard := card_mulAut_of_center_eq_bot hZ
  have hJ : Nat.card J = Open.ordG2 (3 ^ 1) := GH74.card_of_lieModel_G2 (by norm_num) hM
  have hO := ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp.Small.Q3L.card_outer_le_two_g23 hM
  have : Finite (MulAut J) :=
    Finite.of_injective (fun β : MulAut J => (β : J → J)) DFunLike.coe_injective
  have hOpos : 0 < Nat.card (Outer J) := Nat.card_pos
  have h1 := card_le_of_isPGroup_of_card_dvd hP (N := 64 * Nat.card (Outer J)) (u := 66339)
    (by decide) (by omega) (by
      rw [hcard, hJ, show Open.ordG2 (3 ^ 1) = 4245696 by decide]
      exact dvd_of_eq (by ring))
  have h2 : 64 * Nat.card (Outer J) ≤ 128 := by omega
  have h3 : (128 : ℕ) < 2 * (2 ^ 3) ^ 4 := by norm_num
  omega

theorem catSL2OddLieBound_of_inputs (hGLS : GLS3OddLieAutComponentsInput) {n : ℕ}
    (hX : SL2NotOddLieInputAt n) : CatSL2OddLieBound n := by
  rintro J _ _ hJ hna ⟨t, m, p, e, hp, hp2, hadm, hmJ⟩ τ ⟨hτ, D, hD, hDm, -⟩ P hP
  rcases hGLS J t m p e hp hp2 hadm hmJ τ hτ D hD with ⟨τ', n', f', hadm', hm'⟩ |
      ⟨rfl, hG2, -, hL⟩
  · exact (hX (D ⧸ center D) hDm ⟨τ', n', p, f', hp, hp2, hadm', hm'⟩).elim
  · have hDs : IsSimpleGroup D := OddStandard.ONanRec.isSimpleGroup_of_lieModel_PSL hL
    have hZ : center D = ⊥ := GH74.L5U5.center_eq_bot_of_isQuasisimple_of_isSimpleGroup hD.1 hDs
    have h1 := card_of_lieModel_PSL_two_two
      (LinearPilot.lieModel_quotient_center_of_center_eq_bot hZ hL)
    rw [card_of_lieModel_PSL_two_two hDm] at h1
    have hn : 1 ≤ n := (LieModel.admissible hDm).2.1
    obtain rfl : n = 3 := RankThree.PartOne.S12K.ordA_one_inj hn (by norm_num) h1
    exact card_lt_of_isPGroup_mulAut_G2_three hJ hna hG2 hP

end G2Three

end CFSG.SeitzReduction.RankOne
