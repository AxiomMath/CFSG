module

public import CFSG.LocalAnalysis.ComponentClassification.HSFLitL2Model

public section

namespace CFSG.OddStandard.SmallF3.L33.KD.SD

open CFSG Subgroup Equiv
open CFSG.ComponentClassification.HSFLit

theorem conj_mem_R8 {σ ρ : Perm (ZMod 8)} (hσ : σ ∈ H8) (hρ : ρ ∈ R8) : σ * ρ * σ⁻¹ ∈ R8 := by
  obtain ⟨u, b, rfl⟩ := hσ
  obtain ⟨u', c, hu', rfl⟩ := hρ
  rw [aff8_inv, aff8_mul, aff8_mul]
  rcases hu' with rfl | rfl <;> revert u b c <;> decide

@[expose] def S16 : Subgroup (Perm (ZMod 8)) where
  carrier := {g | ∃ u b, aff8 u b = g ∧ dbit8 b = fbit8 u}
  one_mem' := ⟨1, 0, aff8_one, by decide⟩
  mul_mem' := by
    rintro _ _ ⟨u, b, rfl, h⟩ ⟨u', b', rfl, h'⟩
    refine ⟨u * u', b + u * b', (aff8_mul u u' b b').symm, ?_⟩
    obtain ⟨h1, h2⟩ := type8_mul_aux u u' b b'
    rw [h1, h2, h, h']
  inv_mem' := by
    rintro _ ⟨u, b, rfl, h⟩
    refine ⟨u⁻¹, -(u⁻¹ * b), (aff8_inv u b).symm, ?_⟩
    revert u b
    decide

instance : DecidablePred (· ∈ S16) := fun _ =>
  decidable_of_iff (∃ u b, aff8 u b = _ ∧ dbit8 b = fbit8 u) Iff.rfl

theorem S16_le_H8 : S16 ≤ H8 := by
  rintro _ ⟨u, b, rfl, -⟩
  exact aff8_mem_H8 u b

theorem R8_le_S16 : R8 ≤ S16 := by
  rintro _ ⟨u, c, hu, rfl⟩
  exact ⟨u, 2 * c, rfl, by rcases hu with rfl | rfl <;> revert c <;> decide⟩

theorem k8_not_mem_S16 : k8 ∉ S16 := by decide

theorem z8_mul_k8_not_mem_S16 : z8 * k8 ∉ S16 := by decide

end CFSG.OddStandard.SmallF3.L33.KD.SD
