module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs

namespace CFSG.Extraspecial
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public lemma mem_normalizer_inf_centralizer {K : Subgroup G} {a u : G}
    (huK : u ∈ Subgroup.normalizer (K : Set G)) (hua : u * a = a * u) :
    u ∈ Subgroup.normalizer (K ⊓ Subgroup.centralizer ({a} : Set G) : Subgroup G) := by
  have hle : Subgroup.zpowers u ≤
      Subgroup.normalizer ((K ⊓ Subgroup.centralizer ({a} : Set G) : Subgroup G) : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro g hg x hx
    refine ⟨?_, ?_⟩
    · exact (Subgroup.le_normalizer_iff.mp ((Subgroup.zpowers_le).mpr huK)) g hg x hx.1
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hgcomm : Commute g a := by
        rw [← hk]
        exact (show Commute u a from hua).zpow_left k
      have hxcomm : Commute x a := by
        exact Subgroup.mem_centralizer_singleton_iff.mp hx.2
      change g * x * g⁻¹ ∈ Subgroup.centralizer ({a} : Set G)
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact ((hgcomm.mul_left hxcomm).mul_left hgcomm.inv_left).eq
  exact (Subgroup.zpowers_le).mp hle

end CFSG.Extraspecial
