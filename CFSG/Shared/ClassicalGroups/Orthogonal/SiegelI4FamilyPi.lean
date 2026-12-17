module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CFSG.ClassicalGroups.Orthogonal.SiegelI4FamilyPi
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.ClassicalGroups.Orthogonal.SiegelRT1
open Module
variable {K : Type} [Field K] [Finite K] [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Finite K] in
public theorem apply_eq_self_of_map_eq {u : V ≃ₗ[K] V} (hu : u * u = 1) {P : Submodule K V}
    (hP : finrank K P = 1) (hmap : P.map (u : V →ₗ[K] V) = P) : ∀ v ∈ P, u v = v := by
  obtain ⟨p, hp0, rfl⟩ := exists_ne_zero_span_eq_of_finrank_eq_one hP
  have hup : u p ∈ Submodule.span K {p} := by
    rw [← hmap]
    exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self p)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hup
  have hu2 : u (u p) = p := by
    have h := congrArg (fun g : V ≃ₗ[K] V => g p) hu
    simpa using h
  have hss : s * s = 1 := by
    have h1 : (s * s) • p = (1 : K) • p := by
      calc (s * s) • p = s • (s • p) := mul_smul _ _ _
        _ = s • u p := by rw [hs]
        _ = u (s • p) := (map_smul u s p).symm
        _ = u (u p) := by rw [hs]
        _ = (1 : K) • p := by rw [hu2, one_smul]
    exact smul_left_injective K hp0 h1
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs1 : s = 1 := by
    have h3 : (s - 1) * (s - 1) = 0 := by linear_combination hss - s * h2 + h2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h3)
  intro v hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, ← hs, hs1, one_smul]

end CFSG.ClassicalGroups.Orthogonal.SiegelRT1
