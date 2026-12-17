module

public import CFSG.LocalAnalysis.StandardType.GGNbrWeylTypeDefs
public import CFSG.LocalAnalysis.StandardType.GGNbrReflGenNonSplitFamilies
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.LocalAnalysis.StandardType.GGNbrLangWeylRestVac
import CFSG.LocalAnalysis.StandardType.GGCorFourTwoRestSmall
import CFSG.LocalAnalysis.StandardType.GGTableBExcSmallRanks
import CFSG.LocalAnalysis.StandardType.GGTwF4SUThreeRank
import CFSG.LocalAnalysis.StandardType.GGFieldCaseL48TBVac
import CFSG.LocalAnalysis.StandardType.GGSecFiveSplitNbrSmallRank
import CFSG.LocalAnalysis.StandardType.GGNbrTableBExcInduced
import CFSG.LocalAnalysis.StandardType.GGTableBTypeATorus
import Certificates.Certificate8032

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly TableB

private theorem ggWTVac_largeEvenLabelAll_weylTypeNonSplit_of_card_lt {p : ℕ}
    {lab : LargeEvenLabel}
    (h : LargeEvenLabelAll lab fun R _ I _ => IsSimpleGroup R → (∃ a b : R, a * b ≠ b * a) →
      ∀ X : Subgroup (MulAut R), (X : Set (MulAut R)) ⊆ I → IsElemAbelian p X →
        Nat.card X < p ^ 3) :
    LargeEvenLabelAll lab (LargeEvenSimpleGuard fun R _ I _ =>
      ∃ r, GGTorusLift p r R ∧ GGTorusWeylTypeW p r R I) :=
  h.mono fun _ _ _ _ hX hs hna =>
    ⟨0, TypeA.ggTorusLift_zero (two_dvd_natCard_of_isSimpleGroup hs hna),
      ggWTVac_ggTorusWeylTypeW_of_card_lt (hX hs hna)⟩

theorem ggNbrTableBWeylTypeNonSplitOn_vac :
       GGNbrTableBWeylTypeNonSplitOn GGNbrNonSplitVacLabel := by
  intro p hp hp2 lab hlab hV hns
  apply ggWTVac_largeEvenLabelAll_weylTypeNonSplit_of_card_lt
  have hsmall : GGNbrInnerSmallLabel p lab → LargeEvenLabelAll lab fun R _ I _ =>
      IsSimpleGroup R → (∃ a b : R, a * b ≠ b * a) → ∀ X : Subgroup (MulAut R),
        (X : Set (MulAut R)) ⊆ I → IsElemAbelian p X → Nat.card X < p ^ 3 :=
    largeEvenLabelAll_card_lt_innerSmall hp hp2 hlab
  have hnine : GGTableBNbrInnerNineSmallLabel p lab → LargeEvenLabelAll lab fun R _ I _ =>
      IsSimpleGroup R → (∃ a b : R, a * b ≠ b * a) → ∀ X : Subgroup (MulAut R),
        (X : Set (MulAut R)) ⊆ I → IsElemAbelian p X → Nat.card X < p ^ 3 :=
    fun h => hsmall (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hguard : ∀ {P : LargeEvenRawCont}, LargeEvenLabelAll lab P →
      LargeEvenLabelAll lab fun R _ I F => IsSimpleGroup R → (∃ a b : R, a * b ≠ b * a) →
        P R I F := fun h => h.mono fun _ _ _ _ hP _ _ => hP
  rcases hV with ht | ht | ht | ht | ht | ht | ⟨ht | ht, hr⟩ | ⟨ht, hr, hd⟩ | ⟨ht, hr⟩ |
    ⟨ht, hr⟩ | ⟨ht, hr⟩
  · exact hnine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))
  ·
    have hs := largeEvenSplit_of_halfSplit_twF4 ht hns.1
    by_cases hp3 : p = 3
    · subst hp3
      exact hguard (TableBExcSmallRanks.largeEvenLabelAll_card_lt_twF4_of
        (fun a ha K _ _ _ hK _ E hE => TwF4SUThree.ggTwF4ThreeRankInput_holds a ha K hK E hE)
        hp hlab ht hs)
    · exact hguard
        (TableBExcSmallRanks.largeEvenLabelAll_card_lt_twF4_of_ne_three hp3 hp hlab ht hs)
  · exact hnine (Or.inr (Or.inr (Or.inl ht)))
  · exact hnine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, Or.inr hns.2.1⟩)))))))
  · exact hnine (Or.inr (Or.inr (Or.inr (Or.inl ht))))
  · exact hnine (Or.inr (Or.inl ht))
  · exact hnine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hr⟩))))))))
  · exact hguard (largeEvenLabelAll_card_lt_linearTwo hp hp2 hlab (Or.inr ⟨ht, hr⟩))
  ·
    exact hguard (largeEvenLabelAll_card_lt_corFourTwoSmall hp hlab
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hr, hd⟩)))))
      (Or.inr (Or.inr (Or.inl ⟨Or.inl ht, hd⟩))))
  ·
    rcases Nat.lt_or_ge lab.rank 2 with hr1 | hr1
    · exact hguard (largeEvenLabelAll_card_lt_linearTwo hp hp2 hlab
        (Or.inl ⟨ht, by have := hlab.2; simp only [ht] at this; omega⟩))
    · refine hsmall (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨Or.inl ⟨ht, hr1⟩, fun j hj hj3 => ?_⟩)))))
      have hj1 : j = 1 := by simp only [ht, reduceCtorEq, ite_false] at hj3; omega
      subst hj1
      simpa using CFSG.StandardType.not_dvd_sub_of_nonSplit hp hlab hns (by simp [ht, LargeEvenUntwisted])
  ·
    refine hsmall (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨ht, hr⟩, fun j hj hj3 => ?_⟩)))))
    have hj1 : j = 1 := by simp only [ht, ite_true] at hj3; omega
    subst hj1
    simpa using CFSG.StandardType.not_dvd_sub_of_nonSplit hp hlab hns (by simp [ht, LargeEvenUntwisted])
  · exact hguard (largeEvenLabelAll_card_lt_symplecticTwo hp hp2 hlab ht hr)

end CFSG.StandardType

end
