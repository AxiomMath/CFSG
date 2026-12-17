module

public import CFSG.RankThree.PartTwo.Sec18.Notation
import CFSG.RankThree.PartTwo.Sec20.OneTools

namespace CFSG.RankThree.PartTwo.Sec18

public theorem omegaOneCenter_ne_bot189 {S : Type*} [Group S] [Finite S] {J : Subgroup S}
    (hJ : IsPGroup 2 J) (hJ1 : J ≠ ⊥) : CFSG.omegaOneCenter J ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial J := (Subgroup.nontrivial_iff_ne_bot J).mpr hJ1
  have hZ := hJ.center_nontrivial
  intro hbot
  have hdvd : 2 ∣ Nat.card (Subgroup.center J) := by
    obtain ⟨k, hk⟩ := (hJ.to_subgroup (Subgroup.center J)).exists_card_eq
    have h1 : 1 < Nat.card (Subgroup.center J) := Finite.one_lt_card_iff_nontrivial.mpr hZ
    rw [hk] at h1 ⊢
    exact dvd_pow_self 2 (by rintro rfl; simp at h1)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hmem : ((z : J) : S) ∈ CFSG.omegaOneCenter J := by
    rw [Quasithin.SteinbergBK.mem_omegaOneCenter_iff]
    refine ⟨(z : J).2, fun y hy =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨y, hy⟩), ?_⟩
    rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, ← hz, pow_orderOf_eq_one]
    rfl
  rw [hbot, Subgroup.mem_bot] at hmem
  have hz1 : z = 1 := Subtype.ext (Subtype.ext hmem)
  rw [hz1, orderOf_one] at hz
  exact absurd hz (by norm_num)

end CFSG.RankThree.PartTwo.Sec18

namespace CFSG.RankThree.PartTwo.Sec20
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

public theorem normalizer_le_normalizer_fourChar (S : Subgroup G) (i : Fin 4) :
    Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (Sec18.fourChar S i : Set G) := by
  fin_cases i
  · have : (CFSG.omegaOneCenter (⊤ : Subgroup S)).Characteristic :=
      Sec18.Item181ThreeProof.omegaOneCenter_top_characteristic
    exact Holt.General.NoRelevant.normalizer_le_normalizer_map _
  · have : (CFSG.higherElemThompson S 0).Characteristic := Quasithin.SteinbergBK.higherElemThompson_characteristic 0
    exact Holt.General.NoRelevant.normalizer_le_normalizer_map _
  · have : (CFSG.higherElemThompsonOmega S 1).Characteristic :=
      omegaOneCenter_characteristic_of (Quasithin.SteinbergBK.higherElemThompson_characteristic 1)
    exact Holt.General.NoRelevant.normalizer_le_normalizer_map _
  · have : (CFSG.higherElemThompsonOmega S 2).Characteristic :=
      omegaOneCenter_characteristic_of (Quasithin.SteinbergBK.higherElemThompson_characteristic 2)
    exact Holt.General.NoRelevant.normalizer_le_normalizer_map _

end CFSG.RankThree.PartTwo.Sec20
