module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct

public section

namespace CFSG.GroupTheory

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem mul_mem_centralizer_of_isConj_of_inf_centralizer_eq_bot {K : Subgroup G} [K.Normal]
    {z t : G} (hz : z * z = 1) (ht : t * t = 1) (hconj : IsConj z t)
    (hfix : K ⊓ centralizer ({z} : Set G) = ⊥) : t * z ∈ centralizer (K : Set G) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have hfix' : K ⊓ centralizer ({t} : Set G) = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    rw [Subgroup.mem_bot]
    have hk1 : g⁻¹ * k * g ∈ K := by
      have := Subgroup.Normal.conj_mem k hk.1 g⁻¹
      simpa using this
    have hk2 : g⁻¹ * k * g ∈ centralizer ({z} : Set G) := by
      have hkt : k * t = t * k := mem_centralizer_singleton_iff.mp hk.2
      rw [mem_centralizer_singleton_iff]
      rw [← hg] at hkt
      calc g⁻¹ * k * g * z = g⁻¹ * (k * (g * z * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * z * g⁻¹) * k) * g := by rw [hkt]
        _ = z * (g⁻¹ * k * g) := by group
    have hk3 : g⁻¹ * k * g ∈ K ⊓ centralizer ({z} : Set G) := Subgroup.mem_inf.mpr ⟨hk1, hk2⟩
    rw [hfix, Subgroup.mem_bot] at hk3
    calc k = g * (g⁻¹ * k * g) * g⁻¹ := by group
      _ = 1 := by rw [hk3]; group
  have hzK : ∀ k ∈ K, z * k * z⁻¹ ∈ K := fun k hk => by
    simpa using Subgroup.Normal.conj_mem k hk z
  have htK : ∀ k ∈ K, t * k * t⁻¹ ∈ K := fun k hk => by
    simpa using Subgroup.Normal.conj_mem k hk t
  have hzi := conj_eq_inv_of_inf_centralizer_eq_bot hz hzK hfix
  have hti := conj_eq_inv_of_inf_centralizer_eq_bot ht htK hfix'
  rw [Subgroup.mem_centralizer_iff]
  intro k hk
  have h1 : t * (z * k * z⁻¹) * t⁻¹ = k := by
    rw [hzi k hk]
    calc t * k⁻¹ * t⁻¹ = (t * k * t⁻¹)⁻¹ := by group
      _ = k := by rw [hti k hk]; group
  have h2 : (t * z) * k * (t * z)⁻¹ = k := by
    calc (t * z) * k * (t * z)⁻¹ = t * (z * k * z⁻¹) * t⁻¹ := by group
      _ = k := h1
  calc k * (t * z) = (t * z) * k * (t * z)⁻¹ * (t * z) := by rw [h2]
    _ = (t * z) * k := by group

end CFSG.GroupTheory
