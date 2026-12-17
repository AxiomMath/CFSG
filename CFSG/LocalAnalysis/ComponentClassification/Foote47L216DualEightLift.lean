module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.ComponentClassification.Foote47L216

open Subgroup CFSG.ABGLocalTools

variable {G : Type} [Group G] [Finite G]

theorem exists_isSylowOf_le_centralizer_l216 {O H W : Subgroup G} (hOodd : Odd (Nat.card O))
    (hWH : W ≤ normalizer (H : Set G)) (hWp : IsPGroup 2 W)
    (hWOH : ∀ w ∈ W, ∀ h ∈ H, w * h * w⁻¹ * h⁻¹ ∈ O) :
    ∃ V : Subgroup G, IsSylowOf 2 V H ∧ V ≤ centralizer (W : Set G) := by
  obtain ⟨V, hVsyl, hWV⟩ := d8lift_exists_invariant_sylow hWp hWH
  refine ⟨V, hVsyl, fun v hv => ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro w hw
  have hvH : v ∈ H := hVsyl.le hv
  have hwv : w * v * w⁻¹ ∈ V :=
    (Subgroup.mem_normalizer_iff.1 (hWV hw) v).1 hv
  have hcV : w * v * w⁻¹ * v⁻¹ ∈ V := V.mul_mem hwv (V.inv_mem hv)
  have hcO : w * v * w⁻¹ * v⁻¹ ∈ O := hWOH w hw v hvH
  have hbot : V ⊓ O = ⊥ := inf_eq_bot_of_two hVsyl.isPGroup hOodd
  have hc1 : w * v * w⁻¹ * v⁻¹ = 1 := by
    have hmem : w * v * w⁻¹ * v⁻¹ ∈ V ⊓ O := ⟨hcV, hcO⟩
    rw [hbot] at hmem
    exact Subgroup.mem_bot.1 hmem
  calc w * v = w * v * w⁻¹ * v⁻¹ * (v * w) := by group
    _ = v * w := by rw [hc1, one_mul]

end CFSG.ComponentClassification.Foote47L216
