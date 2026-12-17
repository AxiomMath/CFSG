module

public import CFSG.Quasithin.EmptyFaithful.S146zYCfg

public section

namespace CFSG.Quasithin.S146zY

open CFSG.QuasithinUnique

section Config

variable {A : Type} [Group A] {L P T : Subgroup A}

theorem E25Config.exists_sylow_le [Finite A] (h : E25Config L P T) :
    ∃ (S Y : Subgroup ↥L) (k : ℕ), IsSylowTwoOf S ⊤ ∧ S ≤ Y ∧ Nat.card S = 2 ^ k ∧
      Nat.card Y = 25 * 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hle, hp, hidx⟩ := E25Config.isSylowTwoOf_inf h
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hp
  refine ⟨(T ⊓ L).subgroupOf L, (P ⊔ (T ⊓ L)).subgroupOf L, k, ?_, ?_, ?_, ?_⟩
  · exact X1512.sylow_top_iff.mpr
      ⟨hp.of_equiv (Subgroup.subgroupOfEquivOfLe hle).symm, hidx⟩
  · exact Subgroup.subgroupOf_mono L le_sup_right
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hk]
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (E25Config.sup_inf_le h)).toEquiv,
      E25Config.card_sup_inf h, hk]

theorem E25Config.exists_sylow_le_of_card [Finite A] (h : E25Config L P T) {a m : ℕ}
    (hm : ¬ 2 ∣ m) (hL : Nat.card L = 2 ^ a * m) :
    ∃ S Y : Subgroup ↥L, IsSylowTwoOf S ⊤ ∧ S ≤ Y ∧ Nat.card S = 2 ^ a ∧
      Nat.card Y = 25 * 2 ^ a := by
  obtain ⟨S, Y, k, hS, hSY, hSk, hYk⟩ := E25Config.exists_sylow_le h
  have hSa := card_isSylowTwoOf_top hS hm hL
  exact ⟨S, Y, hS, hSY, hSa, by rw [hYk, ← hSk, hSa]⟩

end Config

end CFSG.Quasithin.S146zY
