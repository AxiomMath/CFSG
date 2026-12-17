module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
import CFSG.Mathlib.Data.ZMod.Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.StandardType.SpFrame

theorem zpowers_eq_of_coords {p N : ℕ} (hp : p.Prime)
    {x y z : Fin N → Multiplicative (ZMod p)}
    (hx : ∀ i j, i ≠ j → x i = 1 ∨ x j = 1) (hy : ∀ i j, i ≠ j → y i = 1 ∨ y j = 1)
    (hz : ∀ i j, i ≠ j → z i = 1 ∨ z j = 1) (hx1 : x ≠ 1)
    (hyx : y ∉ Subgroup.zpowers x) (hzx : z ∉ Subgroup.zpowers x)
    (hzD : z ∈ Subgroup.closure ({x, y} : Set (Fin N → Multiplicative (ZMod p)))) :
    Subgroup.zpowers z = Subgroup.zpowers y := by
  have hy1 : y ≠ 1 := fun h => hyx (by rw [h]; exact Subgroup.one_mem _)
  have hz1 : z ≠ 1 := fun h => hzx (by rw [h]; exact Subgroup.one_mem _)
  obtain ⟨i0, hxi0, hxoff⟩ := exists_nontrivial_coord hx hx1
  obtain ⟨j0, hyj0, hyoff⟩ := exists_nontrivial_coord hy hy1
  obtain ⟨k0, hzk0, hzoff⟩ := exists_nontrivial_coord hz hz1
  have hji : j0 ≠ i0 := by
    intro h
    apply hyx
    refine mem_zpowers_of_supported hp i0 (u := x) (w := y) hxoff ?_ hxi0
    intro i hi
    exact hyoff i (fun hij => hi (hij.trans h))
  have hzS : ∀ i, i ≠ i0 → i ≠ j0 → z i = 1 := by
    let S : Subgroup (Fin N → Multiplicative (ZMod p)) :=
      { carrier := {w | ∀ i, i ≠ i0 → i ≠ j0 → w i = 1}
        one_mem' := by intro i _ _; rfl
        mul_mem' := by
          intro a b ha hb i hi hj
          rw [Pi.mul_apply, ha i hi hj, hb i hi hj, one_mul]
        inv_mem' := by
          intro a ha i hi hj
          rw [Pi.inv_apply, ha i hi hj, inv_one] }
    have hle : Subgroup.closure ({x, y} : Set (Fin N → Multiplicative (ZMod p))) ≤ S := by
      rw [Subgroup.closure_le]
      intro w hw
      rcases hw with rfl | rfl
      · intro i hi _; exact hxoff i hi
      · intro i _ hj; exact hyoff i hj
    exact hle hzD
  have hk : k0 = j0 := by
    rcases eq_or_ne k0 i0 with h | h
    · exfalso
      apply hzx
      refine mem_zpowers_of_supported hp i0 (u := x) (w := z) hxoff ?_ hxi0
      intro i hi
      exact hzoff i (fun hik => hi (hik.trans h))
    · rcases eq_or_ne k0 j0 with h2 | h2
      · exact h2
      · exact absurd (hzS k0 h h2) hzk0
  have hzoffj : ∀ i, i ≠ j0 → z i = 1 := by
    intro i hi
    exact hzoff i (fun hik => hi (hik.trans hk))
  have hzjy : z ∈ Subgroup.zpowers y :=
    mem_zpowers_of_supported hp j0 hyoff hzoffj hyj0
  have hyjz : y ∈ Subgroup.zpowers z :=
    mem_zpowers_of_supported hp j0 hzoffj hyoff (by rw [← hk]; exact hzk0)
  exact le_antisymm (Subgroup.zpowers_le.mpr hzjy) (Subgroup.zpowers_le.mpr hyjz)

end CFSG.StandardType.SpFrame
