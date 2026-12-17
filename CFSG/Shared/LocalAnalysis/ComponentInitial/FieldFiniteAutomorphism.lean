module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LocalAnalysis.ComponentInitial.FieldFiniteAutomorphism
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.EvenSmallLie.UnitarySix.YamadaInputs
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups
variable {n : ℕ} {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem eq_sq_of_ne_one (hF : Nat.card F = 4) {σ : F ≃+* F} (hσ : σ ≠ 1) :
    ∀ c, σ c = c ^ 2 := by
  obtain ⟨φ, hφ, hord, hzp, -⟩ := finite_field_automorphism_fixed_field_cardinality
    (F := F) Nat.prime_two (n := 2) (by norm_num) (by rw [hF]; norm_num)
  have hσmem : σ ∈ zpowers φ := hzp ▸ mem_top σ
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hσmem
  rw [← zpow_mod_orderOf, hord] at hσ ⊢
  simp only [Nat.cast_ofNat] at hσ ⊢
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h, zpow_zero] at hσ
    exact absurd rfl hσ
  · intro c
    rw [h, zpow_one, hφ]

end CFSG.EvenSmallLie.UnitarySix.YamadaInputs
