module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.EmptyFaithful.S143UA
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin

namespace S143

namespace InspW2

@[expose] def NoD8 (L : Type*) [Group L] : Prop :=
  ∀ a b : L, a * a = 1 → b * b = 1 → (a * b) ^ 4 = 1 → a * b = b * a

theorem NoD8.of_mulEquiv {L X : Type*} [Group L] [Group X] (e : L ≃* X) (h : NoD8 X) : NoD8 L := by
  intro a b ha hb hab
  apply e.injective
  rw [map_mul, map_mul]
  exact h (e a) (e b) (by rw [← map_mul, ha, map_one]) (by rw [← map_mul, hb, map_one])
    (by rw [← map_mul, ← map_pow, hab, map_one])

theorem noD8_of_sylow_involutions_central {G : Type*} [Group G] [Finite G]
    (h : ∀ S : Sylow 2 G, ∀ x : (S : Subgroup G), x ≠ 1 → x * x = 1 →
      x ∈ Subgroup.center (S : Subgroup G)) : NoD8 G := by
  intro a b ha hb hab
  by_cases ha1 : a = 1
  · rw [ha1, one_mul, mul_one]
  by_cases hb1 : b = 1
  · rw [hb1, one_mul, mul_one]
  obtain ⟨S, hS⟩ := (isPGroup_closure_dihedral ha hb hab).exists_le_sylow
  have haS : a ∈ (S : Subgroup G) := hS (Subgroup.subset_closure (by simp))
  have hbS : b ∈ (S : Subgroup G) := hS (Subgroup.subset_closure (by simp))
  have hc := Subgroup.mem_center_iff.mp
    (h S ⟨a, haS⟩ (fun e => ha1 (congrArg Subtype.val e)) (Subtype.ext ha)) ⟨b, hbS⟩
  exact (congrArg Subtype.val hc).symm

end InspW2

end S143

end CFSG.Quasithin
