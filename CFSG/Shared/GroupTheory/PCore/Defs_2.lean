module

public import CFSG.GroupTheory.PCore.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.ClassicalInvolution.QuaternionStructure

public theorem oddCore_quotient_oddCore_eq_bot (X : Type*) [Group X] [Finite X] :
    oddCore (X ⧸ oddCore X) = ⊥ := by
  let π : X →* X ⧸ oddCore X := QuotientGroup.mk' (oddCore X)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = oddCore X := QuotientGroup.ker_mk' _
  let N : Subgroup X := (oddCore (X ⧸ oddCore X)).comap π
  have hNnormal : N.Normal := (inferInstance : (oddCore (X ⧸ oddCore X)).Normal).comap π
  have hcard : Nat.card N = Nat.card (oddCore X) * Nat.card (oddCore (X ⧸ oddCore X)) := by
    rw [natCard_comap_eq_card_ker_mul π hπ, hker]
  have hodd : Odd (Nat.card N) := by
    rw [hcard]
    exact (odd_natCard_oddCore X).mul (odd_natCard_oddCore _)
  have hle : N ≤ oddCore X := le_sSup ⟨hNnormal, hodd⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := hπ x
  have : y ∈ N := hx
  have hy : y ∈ oddCore X := hle this
  have : π y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
  rw [this]
  exact one_mem _

end CFSG.ClassicalInvolution.QuaternionStructure
