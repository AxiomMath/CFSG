module

public import Mathlib.GroupTheory.Sylow

public section

namespace CFSG.GH74.GLS.Layer3

open Subgroup

theorem exists_conj_mem_sylow_two {X : Type*} [Group X] [Finite X] (S : Sylow 2 X) {s : X}
    (hs : orderOf s = 2) : ∃ g : X, g * s * g⁻¹ ∈ (S : Subgroup X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Subgroup.zpowers s) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hs, pow_one])
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X Q S
  refine ⟨g, ?_⟩
  rw [← hg, Sylow.smul_def, Sylow.pointwise_smul_def]
  exact ⟨s, hQ (Subgroup.mem_zpowers s), by simp⟩

end CFSG.GH74.GLS.Layer3
