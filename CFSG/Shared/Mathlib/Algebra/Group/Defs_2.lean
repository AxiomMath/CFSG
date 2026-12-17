module

public import Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.Algebra.Group.Defs

namespace CFSG.RankThree.PartTwo.Sec11.Item1119Sym

public theorem aux_CenterD_normal_form {G : Type*} [Group G] (a c d : G)
    (hac : a * c = c * a) (had : a * d = d * a) (hcd : c * d = d * c) (z : G)
    (hz : z ∈ Subgroup.closure ({c, a, d} : Set G)) :
    ∃ i j k : ℤ, z = a ^ i * c ^ j * d ^ k := by
  let H : Subgroup G :=
    { carrier := {w | ∃ i j k : ℤ, w = a ^ i * c ^ j * d ^ k}
      mul_mem' := by
        rintro _ _ ⟨i, j, k, rfl⟩ ⟨i', j', k', rfl⟩
        exact ⟨i + i', j + j', k + k', aux_CenterD_comm_pow a c d hac had hcd i j k i' j' k'⟩
      one_mem' := ⟨0, 0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨i, j, k, rfl⟩
        refine ⟨-i, -j, -k, ?_⟩
        apply inv_eq_of_mul_eq_one_right
        rw [aux_CenterD_comm_pow a c d hac had hcd i j k (-i) (-j) (-k)]
        simp }
  have hmem : ∀ w : G, w ∈ H ↔ ∃ i j k : ℤ, w = a ^ i * c ^ j * d ^ k := fun w => Iff.rfl
  have hsub : ({c, a, d} : Set G) ⊆ H := by
    intro w hw
    rcases hw with h | h | h
    · exact (hmem w).2 ⟨0, 1, 0, by simp [h]⟩
    · exact (hmem w).2 ⟨1, 0, 0, by simp [h]⟩
    · exact (hmem w).2 ⟨0, 0, 1, by simp [Set.mem_singleton_iff.mp h]⟩
  have hcl : Subgroup.closure ({c, a, d} : Set G) ≤ H := (Subgroup.closure_le H).2 hsub
  exact (hmem z).1 (hcl hz)

end CFSG.RankThree.PartTwo.Sec11.Item1119Sym
