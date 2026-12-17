module

public import CFSG.GH74.GLS.C3.Layer1.BkS4Wr
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge

public section

namespace CFSG.GH74.GLS.Th2.L627

open Subgroup CFSG CFSG.ABGLocalTools CFSG.GH74.GLS CFSG.GH74.GLS.C3.Layer1 CFSG.GH74.GLS.C3.Layer1.Bk

variable {G : Type} [Group G] [Finite G]

theorem card_le_twoPartCard {A X : Subgroup G} (hA : IsPGroup 2 ↥A) (hAX : A ≤ X) :
    Nat.card ↥A ≤ twoPartCard X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hT, hAT⟩ := Bk.exists_isSylowOf_ge_two hA hAX
  have h1 := hT.card_eq
  exact (Subgroup.card_le_of_le hAT).trans (by rw [h1]; rfl)

omit [Finite G] in
theorem sup_zpowers_le {S T : Subgroup G} {a : G} (hTS : T ≤ S) (ha : a ∈ S) :
    T ⊔ zpowers a ≤ S := sup_le hTS (zpowers_le.2 ha)

theorem two_mul_card_le {S T : Subgroup G} (hS : IsPGroup 2 ↥S) (hTS : T ≤ S) (hne : T ≠ S) :
    2 * Nat.card ↥T ≤ Nat.card ↥S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hS.exists_card_eq
  have hTp : IsPGroup 2 ↥T := hS.to_le hTS
  obtain ⟨j, hj⟩ := hTp.exists_card_eq
  have hlt : Nat.card ↥T < Nat.card ↥S := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hTS) fun h => hne ?_
    exact Subgroup.eq_of_le_of_card_ge hTS h.symm.le
  rw [hj, hk] at hlt
  have hjk : j < k := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  rw [hj, hk, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) hjk

end CFSG.GH74.GLS.Th2.L627
