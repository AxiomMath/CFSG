module

public import CFSG.LocalAnalysis.OddStandard.Solomon75StdPermLift
public import CFSG.LocalAnalysis.OddStandard.Solomon75StdPermBound

public section

namespace CFSG.OddStandard.Solomon75

open Equiv Equiv.Perm Subgroup CFSG.GH74.GLS
open scoped commutatorElement
open AhatData

variable {n : ℕ} {K : Type} [Group K]

theorem card_altFixOf_mul_two (σ : Perm (Fin n)) (hf : 2 ≤ n - σ.supportFinset.card) :
    Nat.card (altFixOf σ) * 2 = (n - σ.supportFinset.card).factorial := by
  classical
  have hF : Nat.card {x : Fin n // σ x = x} = n - σ.supportFinset.card := by
    rw [Nat.card_eq_fintype_card]
    have := Equiv.Perm.card_fixedPoints σ
    rw [Equiv.Perm.sum_cycleType, Fintype.card_fin] at this
    exact this
  have h1 := card_alternatingGroup_mul_two (β := {x : Fin n // σ x = x}) (by omega)
  rw [hF] at h1
  rw [altFixOf_eq_map_ofSubtype, Subgroup.card_map_of_injective Equiv.Perm.ofSubtype_injective]
  exact h1

theorem center_le_altFixOf_comap (C : AhatData.CoverSetup n K) (σ : Perm (Fin n)) :
    center K ≤ (altFixOf σ).comap C.ρ := fun x hx => by
  rw [Subgroup.mem_comap, (C.ρ_eq_one_iff).2 hx]
  exact (altFixOf σ).one_mem

end CFSG.OddStandard.Solomon75
