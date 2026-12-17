module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Trace.Defs
import CFSG.Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Module.ZMod

namespace CFSG.ComponentClassification.GMS78.VLike
variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

public theorem exists_ne_zero_trace_mul_eq_zero_of_ne_top {H : AddSubgroup K} (hH : H ≠ ⊤) :
    ∃ β : K, β ≠ 0 ∧ ∀ y ∈ H, Algebra.trace (ZMod 2) K (β * y) = 0 := by
  let p : Submodule (ZMod 2) K := AddSubgroup.toZModSubmodule 2 H
  have hp : p < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hH (eq_top_iff.mpr fun y _ => ?_)
    have hy : y ∈ p := h ▸ Submodule.mem_top
    exact hy
  obtain ⟨f, hf0, hpf⟩ := Submodule.exists_le_ker_of_lt_top p hp
  obtain ⟨β, hβ⟩ := exists_eq_trace_mul f
  refine ⟨β, fun h0 => hf0 (LinearMap.ext fun y => ?_), fun y hy => ?_⟩
  · rw [hβ, h0, zero_mul, map_zero, LinearMap.zero_apply]
  · rw [← hβ]
    exact hpf (show y ∈ p from hy)

end CFSG.ComponentClassification.GMS78.VLike
