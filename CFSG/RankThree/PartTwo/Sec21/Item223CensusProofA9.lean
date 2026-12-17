module

public import CFSG.RankThree.PartTwo.Sec21.Item223CensusProofSporadic
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public section

namespace CFSG.RankThree.PartTwo.Sec21

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projSL)

namespace Item223CensusProof

theorem noL2Inner223_alternatingGroup_nine : NoL2Inner223 (alternatingGroup (Fin 9)) := by
  intro Kb m a ⟨eK⟩ hm1 hmo haZ ha3 hcomm
  have : IsSimpleGroup (alternatingGroup (Fin 9)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; norm_num)
  have hZ : Subgroup.center (alternatingGroup (Fin 9)) = ⊥ :=
    EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card (by rw [card_alt9]; norm_num)
  rw [hZ, Subgroup.mem_bot] at haZ ha3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have ha : orderOf a = 3 := orderOf_eq_prime ha3 haZ
  have hdvd := two_pow_sub_one_dvd_card (by omega) eK
  rw [card_alt9] at hdvd
  have hm3 : m = 3 := by
    by_contra hm3
    have hcheck : ∀ m < 18, 1 < m → Odd m → m ≠ 3 → ¬ 2 ^ m - 1 ∣ 181440 := by decide
    by_cases hmb : m < 18
    · exact hcheck m hmb hm1 hmo hm3 hdvd
    · have h1 : 2 ^ 18 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
  subst hm3
  have hK : Nat.card Kb = 504 := by
    rw [Nat.card_congr eK.toEquiv, card_projSL_two 3 (by norm_num)]
    norm_num
  have : Finite Kb := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 7 (by rw [hK]; norm_num)
  have hc' : orderOf (c : alternatingGroup (Fin 9)) = 7 := by rwa [Subgroup.orderOf_coe]
  have hac : Commute a (c : alternatingGroup (Fin 9)) := hcomm c c.2
  have h21 : orderOf (a * c) = 21 := by
    rw [hac.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hc']; norm_num), ha, hc']
  exact orderOf_ne_twentyOne _ (by rwa [Subgroup.orderOf_coe])

end Item223CensusProof

open Item223CensusProof

theorem census223A9_holds : Census223A9 :=
  Or.inr noL2Inner223_alternatingGroup_nine

end CFSG.RankThree.PartTwo.Sec21
