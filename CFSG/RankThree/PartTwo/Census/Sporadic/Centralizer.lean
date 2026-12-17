module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

public section

namespace CFSG.RankThree.PartTwo.Census

theorem card_inf_centralizer_conj {M : Type*} [Group M] (K : Subgroup M) {c : M}
    (hc : ∀ m ∈ K, c * m * c⁻¹ ∈ K) (hc' : ∀ m ∈ K, c⁻¹ * m * c ∈ K) (t : M) :
    Nat.card ↥(K ⊓ Subgroup.centralizer ({c * t * c⁻¹} : Set M)) =
      Nat.card ↥(K ⊓ Subgroup.centralizer ({t} : Set M)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨c⁻¹ * x * c, hc' _ x.2.1, ?_⟩
      invFun := fun y => ⟨c * y * c⁻¹, hc _ y.2.1, ?_⟩
      left_inv := fun x => Subtype.ext (by simp only; group)
      right_inv := fun y => Subtype.ext (by simp only; group) }
  · have hx := Subgroup.mem_centralizer_singleton_iff.1 x.2.2
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    calc c⁻¹ * x * c * t = c⁻¹ * (x * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * t * c⁻¹) * x) * c := by rw [hx]
      _ = t * (c⁻¹ * x * c) := by group
  · have hy := Subgroup.mem_centralizer_singleton_iff.1 y.2.2
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    calc c * y * c⁻¹ * (c * t * c⁻¹) = c * (y * t) * c⁻¹ := by group
      _ = c * (t * y) * c⁻¹ := by rw [hy]
      _ = c * t * c⁻¹ * (c * y * c⁻¹) := by group

end CFSG.RankThree.PartTwo.Census
