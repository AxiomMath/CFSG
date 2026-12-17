module

public import CFSG.ClassicalInvolution.Asc77.AscIH8Bridge
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.ClassicalInvolution.Uniform
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open scoped MatrixGroups commutatorElement
set_option linter.unusedSectionVars false
variable {M : Type} {X : Type} [Group M] [Group X]

public theorem uniqueInvolution_map [Finite M] (ψ : M →* X) {R : Subgroup M}
    (e : R ≃* SL(2, GaloisField 3 1)) (hcard : Nat.card (R.map ψ) = 24) :
    IsUniqueInvolution (R.map ψ) (ψ (sl2Inv e)) ∧ ∀ r ∈ R, ∀ s ∈ R, ψ r = ψ s → r = s := by
  have hFcard : Nat.card (GaloisField 3 1) = 3 := by
    rw [GaloisField.card 3 1 (by norm_num)]
    norm_num
  have hodd : Odd (Nat.card (GaloisField 3 1)) := by rw [hFcard]; decide
  have hRcard : Nat.card R = Nat.card (R.map ψ) := by
    rw [hcard, Nat.card_congr e.toEquiv]
    exact Q3.Q3Z.card_sl2_three
  have hinj := injOn_of_natCard_map ψ hRcard
  refine ⟨⟨Subgroup.mem_map_of_mem ψ (sl2Inv_mem e), ?_, ?_, ?_⟩, hinj⟩
  · intro h
    apply sl2Inv_ne_one hodd e
    exact hinj _ (sl2Inv_mem e) 1 R.one_mem (h.trans (map_one ψ).symm)
  · rw [← map_mul, sl2Inv_mul_self hodd e, map_one]
  · rintro _ ⟨r, hr, rfl⟩ hy
    have hrr : r * r = 1 :=
      hinj _ (R.mul_mem hr hr) 1 R.one_mem (by rw [map_mul, hy, map_one])
    by_cases hr1 : r = 1
    · left
      rw [hr1, map_one]
    · right
      have h2 : orderOf r = 2 := orderOf_eq_prime (by rwa [pow_two]) hr1
      rw [eq_sl2Inv_of_orderOf_eq_two hodd e hr h2]

end CFSG.ClassicalInvolution.Uniform
