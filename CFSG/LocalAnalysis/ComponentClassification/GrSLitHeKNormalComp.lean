module

public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.ComponentClassification.GrSLit.HeKN

open CFSG Subgroup
open scoped commutatorElement

variable {X : Type} [Group X]

theorem subgroupOf_map_conj (D K : Subgroup X) (g : ↥D) :
    (K.subgroupOf D).map (MulAut.conj g).toMonoidHom =
      (K.map (MulAut.conj (g : X)).toMonoidHom).subgroupOf D := by
  ext x
  simp only [mem_map, mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y : X), hy, by simp⟩
  · rintro ⟨k, hk, hkx⟩
    have hkD : k ∈ D := by
      have : k = (g : X)⁻¹ * (x : X) * (g : X) := by rw [← hkx]; group
      rw [this]
      exact mul_mem (mul_mem (inv_mem g.2) x.2) g.2
    refine ⟨⟨k, hkD⟩, hk, ?_⟩
    exact Subtype.ext (by simpa using hkx)

theorem isComponent_map_conj [Finite X] {D K : Subgroup X}
    (hK : IsComponent (K.subgroupOf D)) (g : ↥D) :
    IsComponent ((K.map (MulAut.conj (g : X)).toMonoidHom).subgroupOf D) := by
  rw [← subgroupOf_map_conj]
  exact LocalCores.isComponent_map_mulEquiv (MulAut.conj g) hK

end CFSG.ComponentClassification.GrSLit.HeKN
