module

public import CFSG.LargeExtraspecial.S14SMHLevi
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.GF2Type.SmithTypeE.E7
open Subgroup
open CFSG.LargeExtraspecial
open CFSG.LargeExtraspecial.S14
variable {G : Type} [Group G] [Finite G]

public theorem toMbar_injective_of_simple (S : Setting G) {K : Subgroup G} (hKM : K ≤ S.M)
    [IsSimpleGroup K] (h2 : 2 < Nat.card K) : Function.Injective (SMH.toMbar S hKM) := by
  have : Finite S.Mbar := Bridge.finite_Mbar S
  have hker : (SMH.toMbar S hKM).ker = ⊥ := by
    rcases (SMH.toMbar S hKM).normal_ker.eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      have hKQ : ∀ k : K, (k : G) ∈ S.QG := fun k => by
        have h1 : k ∈ (SMH.toMbar S hKM).ker := by rw [h]; exact mem_top _
        rw [MonoidHom.mem_ker] at h1
        exact (S.ρ_eq_one_iff ⟨k, hKM k.2⟩).mp (congrArg Subtype.val h1)
      have hp : IsPGroup 2 K := fun k => by
        obtain ⟨n, hn⟩ := S.isPGroup_QG ⟨k, hKQ k⟩
        exact ⟨n, Subtype.ext (by simpa using congrArg Subtype.val hn)⟩
      rw [card_eq_two_of_isPGroup hp] at h2
      exact lt_irrefl _ h2
  exact (MonoidHom.ker_eq_bot_iff _).mp hker

end CFSG.GF2Type.SmithTypeE.E7
