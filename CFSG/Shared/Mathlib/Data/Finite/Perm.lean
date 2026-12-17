module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Finite.Perm

namespace CFSG.EvenSporadicStandard.Induction.Balance
open Subgroup

public theorem card_dvd_factorial_index {M : Type*} [Group M] [Finite M] [IsSimpleGroup M]
    {S : Subgroup M} (hS : S ≠ ⊤) : Nat.card M ∣ S.index.factorial := by
  have hker : (MulAction.toPermHom M (M ⧸ S)).ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MulAction.toPermHom M (M ⧸ S)).ker with h | h
    · exact h
    · exfalso
      apply hS
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ (MulAction.toPermHom M (M ⧸ S)).ker := h ▸ mem_top g
      have h1 : (MulAction.toPermHom M (M ⧸ S) g) (QuotientGroup.mk (1 : M)) =
          QuotientGroup.mk 1 := by
        rw [MonoidHom.mem_ker.1 hg]
        rfl
      have h3 : (MulAction.toPermHom M (M ⧸ S) g) (QuotientGroup.mk (1 : M)) =
          QuotientGroup.mk (g * 1) := rfl
      rw [mul_one] at h3
      have h4 := QuotientGroup.eq.1 (h3.symm.trans h1)
      simpa using h4
  have hinj : Function.Injective (MulAction.toPermHom M (M ⧸ S)) :=
    (MonoidHom.ker_eq_bot_iff _).1 hker
  have h := Subgroup.card_dvd_of_injective _ hinj
  rw [Nat.card_perm, ← Subgroup.index_eq_card] at h
  exact h

end CFSG.EvenSporadicStandard.Induction.Balance
