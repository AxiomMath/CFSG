module

public import Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

namespace CFSG.AGLEmbedding

public theorem eq_top_of_perfect_of_index_le_four {W : Type*} [Group W] [Finite W]
    (hW : commutator W = ⊤) (St : Subgroup W) (h4 : St.index ≤ 4) : St = ⊤ := by
  classical
  set φ := MulAction.toPermHom W (W ⧸ St) with hφ
  have hsolv : Group.IsSolvable (Equiv.Perm (W ⧸ St)) := Equiv.Perm.isSolvable h4
  have hrange : ⁅φ.range, φ.range⁆ = φ.range := by
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hW]
  have hbot : φ.range = ⊥ := eq_bot_of_commutator_eq_self_of_le (Z := ⊤) le_top
    (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv).symm.toMonoidHom)
      (MulEquiv.surjective _)) hrange
  rw [eq_top_iff]
  intro w _
  have h1 : φ w = 1 := by
    have : φ w ∈ φ.range := ⟨w, rfl⟩
    rw [hbot] at this
    exact Subgroup.mem_bot.mp this
  have h2 : w • ((1 : W) : W ⧸ St) = ((1 : W) : W ⧸ St) := by
    have := congrArg (fun σ : Equiv.Perm (W ⧸ St) => σ ((1 : W) : W ⧸ St)) h1
    simpa [hφ] using this
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one] at h2
  simpa using St.inv_mem h2

end CFSG.AGLEmbedding

namespace CFSG.Quasithin.H13
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem commutator_sup_sup_le {H N : Subgroup G}
    (hH : H ≤ Subgroup.normalizer (N : Set G)) : ⁅H ⊔ N, H ⊔ N⁆ ≤ ⁅H, H⁆ ⊔ N := by
  have hHN : H ⊔ N ≤ Subgroup.normalizer (N : Set G) := sup_le hH Subgroup.le_normalizer
  calc ⁅H ⊔ N, H ⊔ N⁆ ≤ ⁅H, H ⊔ N⁆ ⊔ N := commutator_sup_le_sup hH hHN
    _ ≤ (⁅H, H⁆ ⊔ N) ⊔ N := by
        refine sup_le_sup_right ?_ N
        rw [Subgroup.commutator_comm H (H ⊔ N)]
        exact commutator_sup_le_sup hH hH
    _ = ⁅H, H⁆ ⊔ N := by rw [sup_assoc, sup_idem]

end CFSG.Quasithin.H13
