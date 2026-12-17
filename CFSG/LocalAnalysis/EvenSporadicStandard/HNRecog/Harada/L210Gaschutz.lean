module

public import CFSG.SignalizerFunctorTheorem.McBride.Prelim.Gaschutz
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.GroupTheory.Index

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Harada

open Subgroup
open scoped Pointwise

theorem exists_complement_of_two_sylow_complement {Γ : Type*} [Group Γ] [Finite Γ]
    {K D : Subgroup Γ} [K.Normal] [IsMulCommutative K] (hK : IsPGroup 2 K) (_hD : IsPGroup 2 D)
    (hKD : K ⊓ D = ⊥)
    (hcard : Nat.card K * Nat.card D = 2 ^ (Nat.card Γ).factorization 2) :
    ∃ C : Subgroup Γ, K ⊓ C = ⊥ ∧ K ⊔ C = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_sup : Nat.card ↥(K ⊔ D) = 2 ^ (Nat.card Γ).factorization 2 :=
    (Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs.L3YC.card_sup_eq_mul hKD).trans hcard
  let P : Sylow 2 Γ := Sylow.ofCard (K ⊔ D) hcard_sup
  obtain ⟨C, h1, h2⟩ :=
    CFSG.SignalizerFunctorTheorem.McBride.exists_complement_of_sylow_complement
      Nat.prime_two hK P (by rw [Sylow.coe_ofCard]; exact le_sup_left) hKD
      (by rw [Sylow.coe_ofCard])
  exact ⟨C, h1, h2⟩

end CFSG.EvenSporadicStandard.HNRecog.Harada
