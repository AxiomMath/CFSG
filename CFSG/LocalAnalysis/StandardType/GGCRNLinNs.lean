module

public import CFSG.LocalAnalysis.StandardType.GGTableBRank
public import CFSG.LocalAnalysis.StandardType.GGTableBNoncyclic
import CFSG.HardMathSupport.Timmesfeld.Coordinator.ElemAbelianComplement
import CFSG.LocalAnalysis.StandardType.GGTableBTwoThreeTorus
import CFSG.LocalAnalysis.StandardType.GGTableBTypeACover
import CFSG.LocalAnalysis.StandardType.GGTableBTypeATransport
import CFSG.LocalAnalysis.StandardType.Marking

public section

namespace CFSG.StandardType

open Matrix CFSG CFSG.Assembly CFSG.LocalAnalysis.ComponentInitial.LinearFlag

private theorem crnb_torusLift_nine {K : Type} [Field K] [Finite K] [CharP K 2] {d : ℕ}
    (hd : 24 ≤ d) (h3 : ¬ 3 ∣ Nat.card K - 1) : GGTorusLift 3 9 (projectiveSL d K) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨T, hT, hTcard, hTE⟩ := TwoThree.exists_torus_commSub (K := K) m
  obtain ⟨E₀, hE₀T, hE₀, hE₀card, -⟩ :=
    CFSG.HardMathSupport.Timmesfeld.Coordinator.exists_elemAbelian_le_inf_eq_bot Nat.prime_three
      hT (bot_le : (⊥ : Subgroup (SpecialLinearGroup (Fin (m + 2)) K)) ≤ T) 9 (by
        rw [Subgroup.card_bot, mul_one, hTcard]
        exact Nat.pow_le_pow_right (by norm_num) (by omega))
  exact SCFourCover.ggTorusLift_of_normalizes_scalarFree (TypeA.slHasSections_of_five_le (by omega)) hE₀
    hE₀card (fun g hg hgs => SCFourCover.slScalar_eq_one_of_pow_three h3 hgs (hE₀.2 g hg))
    (TwoThree.unipSub_ne_bot (by omega)) (TwoThree.isPGroup_unipSub _)
    ((hE₀T.trans hTE).trans (TwoThree.commSub_le_normalizer_unipSub _))

theorem ggCRN_lift_A_nonsplit {lab : LargeEvenLabel} (hlab : LargeEvenInLambda2 lab)
    (htag : lab.tag = .A) (hd : 24 ≤ lab.rank + 1) (h3 : 3 ∣ 2 ^ lab.n + 1) :
    LargeEvenLabelAll lab fun R _ _ _ => GGTorusLift 3 9 R := by
  obtain ⟨t, l, n⟩ := lab
  dsimp only at htag h3 hd ⊢
  subst htag
  intro Q hQ
  dsimp only [CFSG.StandardType.LargeEvenRawDatum] at hQ ⊢
  obtain ⟨K, _, _, hK, hQ'⟩ := hQ
  have : CharP K 2 := CFSG.StandardType.charP_two_of_card hK
  have h3K : ¬ 3 ∣ Nat.card K - 1 := by
    rw [hK]
    omega
  exact ⟨K, inferInstance, inferInstance, hK, hQ',
    TableBF4.ggTorusLift_of_mulEquiv (TypeA.recipeEquiv (l + 1) K)
      (crnb_torusLift_nine hd h3K)⟩

end CFSG.StandardType

end
