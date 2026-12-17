module

public import CFSG.Quasithin.Background.C2Blocks
import CFSG.FeitThompson.OddOrderTheorem

namespace CFSG.Quasithin.H13.Sec1211Nq

public theorem isSolvable_of_isBorelIn {Γ : Type} [Group Γ] [Finite Γ] {X B : Subgroup Γ}
    (h : CFSG.Quasithin.IsBorelIn X B) : Group.IsSolvable ↥B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, rfl⟩ := h
  set B := X ⊓ Subgroup.normalizer (S : Set Γ) with hB
  have hSB : S ≤ B := le_inf hS.1 Subgroup.le_normalizer
  have hN : (S.subgroupOf B).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hSB).mpr inf_le_right
  have hodd : Odd (Nat.card (↥B ⧸ S.subgroupOf B)) := by
    rw [← Subgroup.index_eq_card]
    have h1 := Subgroup.relIndex_mul_relIndex S B X hSB inf_le_left
    have h2 : ¬ 2 ∣ S.relIndex B := fun h2 =>
      hS.2.2 (show 2 ∣ S.relIndex X by rw [← h1]; exact dvd_mul_of_dvd_left h2 _)
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)
  have : Group.IsSolvable (↥B ⧸ S.subgroupOf B) := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have : Group.IsNilpotent ↥(S.subgroupOf B) := (hS.2.1.comap_subtype).isNilpotent
  exact Group.isSolvable_of_subgroup_quotient (S.subgroupOf B)

end CFSG.Quasithin.H13.Sec1211Nq
