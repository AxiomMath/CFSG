module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.Algebra.Group.Subgroup.Pointwise

public section

namespace CFSG.Walter.W67

namespace JRBasic

open scoped Pointwise

variable {G : Type*} [Group G]

theorem normalizer_conj_smul (g : G) (H : Subgroup G) :
    Subgroup.normalizer ((MulAut.conj g • H : Subgroup G) : Set G) =
      MulAut.conj g • Subgroup.normalizer (H : Set G) := by
  ext n
  rw [l3syl_mem_conj_smul_iff, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hn y
    have := hn (g * y * g⁻¹)
    rw [l3syl_mem_conj_smul_iff, l3syl_mem_conj_smul_iff] at this
    rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group,
      show g⁻¹ * (n * (g * y * g⁻¹) * n⁻¹) * g = g⁻¹ * n * g * y * (g⁻¹ * n * g)⁻¹ by group]
      at this
  · intro hn y
    rw [l3syl_mem_conj_smul_iff, l3syl_mem_conj_smul_iff]
    have := hn (g⁻¹ * y * g)
    rwa [show g⁻¹ * n * g * (g⁻¹ * y * g) * (g⁻¹ * n * g)⁻¹ = g⁻¹ * (n * y * n⁻¹) * g by group]
      at this

theorem card_conj_smul' (g : G) (H : Subgroup G) :
    Nat.card (MulAut.conj g • H : Subgroup G) = Nat.card H :=
  (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) H).toEquiv).symm

theorem exists_conj_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) :
    ∃ g : G, (Q : Subgroup G) = MulAut.conj g • (P : Subgroup G) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  exact ⟨g, by rw [← hg, Sylow.coe_subgroup_smul]⟩

end JRBasic

end CFSG.Walter.W67
