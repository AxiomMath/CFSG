module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.FieldTheory.Finite.Trace

public section

namespace CFSG.ComponentClassification.GMS78.VLike

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

theorem exists_trace_mul_ne_zero {γ : K} (hγ : γ ≠ 0) :
    ∃ y, Algebra.trace (ZMod 2) K (γ * y) ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := Algebra.trace_surjective (ZMod 2) K 1
  exact ⟨y₀ / γ, by rw [mul_div_cancel₀ _ hγ, hy₀]; exact one_ne_zero⟩

theorem exists_trace_mul_eq_of_ker_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (M : V →ₗ[ZMod 2] K) (g : V →ₗ[ZMod 2] ZMod 2) (hg : ∀ v, M v = 0 → g v = 0) :
    ∃ δ : K, ∀ v, g v = Algebra.trace (ZMod 2) K (δ * M v) := by
  have hmem : g ∈ (LinearMap.ker M).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator g).mpr fun v hv => hg v hv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨h, rfl⟩ := hmem
  obtain ⟨δ, hδ⟩ := exists_eq_trace_mul h
  exact ⟨δ, fun v => by rw [LinearMap.dualMap_apply, hδ]⟩

end CFSG.ComponentClassification.GMS78.VLike
