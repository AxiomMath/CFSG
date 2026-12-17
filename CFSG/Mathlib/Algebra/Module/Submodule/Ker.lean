module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Submodule.Ker`

Lemmas about notions from `Mathlib.Algebra.Module.Submodule.Ker` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module Module.End
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem isCompl_eigen (h2 : (2 : k) ≠ 0) {x : End k V}
    (hx : x * x = 1) : IsCompl (LinearMap.ker (x - 1)) (LinearMap.ker (x + 1)) := by
  have hxx : ∀ v, x (x v) = v := fun v => by rw [← mul_apply_eq_comp, hx, one_apply_eq_self]
  refine ⟨Submodule.disjoint_def.mpr fun v hv hv' => ?_,
    Submodule.codisjoint_iff_exists_add_eq.mpr fun v => ?_⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
    rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, hv] at hv'
    have h3 : (2 : k) • v = 0 := by rw [two_smul]; exact hv'
    exact (smul_eq_zero.mp h3).resolve_left h2
  · refine ⟨(2 : k)⁻¹ • (v + x v), (2 : k)⁻¹ • (v - x v), ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_add, hxx,
        add_comm (x v), sub_self]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, map_smul, map_sub, hxx,
        ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul k v, smul_smul, inv_mul_cancel₀ h2,
        one_smul]

end

section

variable {E : Type} [Field E] {V : Type*} [AddCommGroup V] [Module E V]

theorem isCompl_ker_sq_one (h2 : (2 : E) ≠ 0) {T : Module.End E V}
    (hT : T * T = 1) : IsCompl (LinearMap.ker (T - 1)) (LinearMap.ker (T + 1)) := by
  have hTT : ∀ v, T (T v) = v := fun v => by
    rw [← mul_apply_eq_comp, hT, one_apply_eq_self]
  refine ⟨Submodule.disjoint_def.mpr fun v hv hv' => ?_,
    Submodule.codisjoint_iff_exists_add_eq.mpr fun v => ?_⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
    rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, hv] at hv'
    have h3 : (2 : E) • v = 0 := by rw [two_smul]; exact hv'
    exact (smul_eq_zero.mp h3).resolve_left h2
  · refine ⟨(2 : E)⁻¹ • (v + T v), (2 : E)⁻¹ • (v - T v), ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_add, hTT,
        add_comm (T v), sub_self]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, map_smul, map_sub, hTT,
        ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul E v, smul_smul, inv_mul_cancel₀ h2,
        one_smul]

end

section

section

open Module LinearMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem lineFix_iff {g : Module.End K V} {x : V} : x ∈ ker (g - 1) ↔ g x = x := by
  rw [mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]

end

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem mem_ker_sub_one_iff {f : Module.End K V} {v : V} :
    v ∈ LinearMap.ker (f - 1) ↔ f v = v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]

end

end

end CFSG
