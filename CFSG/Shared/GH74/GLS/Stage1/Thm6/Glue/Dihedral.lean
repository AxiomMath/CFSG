module

public import CFSG.GH74.GLS.Stage1.Thm6.Glue.Dihedral
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.GH74.GLS.Stage1.Thm6.Glue.A7

public theorem exists_three_cycle_action {Y : Type*} [Group Y] {W : Subgroup Y} (hW : Dihedral.IsEA W)
    (hc : Nat.card W = 4)
    (hY : Nonempty (Y ≃* alternatingGroup (Fin 4)) ∨ Nonempty (Y ≃* Equiv.Perm (Fin 4))) :
    ∃ m : Y, m ^ 3 = 1 ∧ ∃ w ∈ W, m * w * m⁻¹ ≠ w := by
  obtain ⟨a, ha, -, -, ha1, -, -⟩ := exists_two_ne_of_card_four W hc
  have hcA : ∃ c : alternatingGroup (Fin 4), c ^ 3 = 1 ∧ ∀ w : alternatingGroup (Fin 4),
      w * w = 1 → w ≠ 1 → c * w * c⁻¹ ≠ w := by
    refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
      by decide, by decide⟩
  have hcS : ∃ c : Equiv.Perm (Fin 4), c ^ 3 = 1 ∧ ∀ w : Equiv.Perm (Fin 4),
      w * w = 1 → w ≠ 1 → c * w * c⁻¹ ≠ w := by
    refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
  rcases hY with ⟨⟨e₂⟩⟩ | ⟨⟨e₂⟩⟩
  · obtain ⟨c, hc3, hcw⟩ := hcA
    refine ⟨e₂.symm c, by rw [← map_pow, hc3, map_one], a, ha, fun h => ?_⟩
    apply hcw (e₂ a) (by rw [← map_mul, (hW a ha).1, map_one])
      (fun h1 => ha1 (e₂.injective (by rw [h1, map_one])))
    have := congrArg e₂ h
    simpa using this
  · obtain ⟨c, hc3, hcw⟩ := hcS
    refine ⟨e₂.symm c, by rw [← map_pow, hc3, map_one], a, ha, fun h => ?_⟩
    apply hcw (e₂ a) (by rw [← map_mul, (hW a ha).1, map_one])
      (fun h1 => ha1 (e₂.injective (by rw [h1, map_one])))
    have := congrArg e₂ h
    simpa using this

end CFSG.GH74.GLS.Stage1.Thm6.Glue.A7

namespace CFSG.GH74.GLS.Stage1.Thm6.Glue.A7

public theorem isEA_of_isElementaryAbelian {X : Type*} [Group X] {A : Subgroup X}
    (hA : IsElementaryAbelian 2 ↥A) : Dihedral.IsEA A := by
  intro a ha
  refine ⟨?_, fun b hb => ?_⟩
  · have := elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := A) a ha
    rwa [pow_two] at this
  · have := (IsMulCommutative.is_comm (M := ↥A)).comm ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this

end CFSG.GH74.GLS.Stage1.Thm6.Glue.A7
