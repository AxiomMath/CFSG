module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import CFSG.GroupTheory.QuaternionCentralizers
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.Quasithin

public theorem card_le_four_of_dihedral_sq {m : ℕ} [NeZero m]
    (E : Subgroup (DihedralGroup (2 * m))) (hE : ∀ x ∈ E, x * x = 1) : Nat.card E ≤ 4 := by
  classical
  have hr : ∀ j : ZMod (2 * m), DihedralGroup.r j ∈ E → j = 0 ∨ j = (m : ZMod (2 * m)) := by
    intro j hj
    have h := hE _ hj
    rw [DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq, ← two_mul] at h
    exact (CFSG.GroupTheory.two_mul_eq_zero_iff_zmod j).mp h
  have hle : ∀ F : Finset (DihedralGroup (2 * m)), (∀ x ∈ E, x ∈ F) → Nat.card E ≤ F.card := by
    intro F hF
    have h1 := Nat.card_le_card_of_injective (fun x : E => (⟨x, hF x x.2⟩ : F))
      fun a b hab => Subtype.ext (by simpa using hab)
    rwa [Nat.card_eq_finsetCard] at h1
  by_cases hs : ∃ i, DihedralGroup.sr i ∈ E
  · obtain ⟨i, hi⟩ := hs
    refine (hle {DihedralGroup.r 0, DihedralGroup.r (m : ZMod (2 * m)), DihedralGroup.sr i,
      DihedralGroup.sr (i + (m : ZMod (2 * m)))} fun x hx => ?_).trans Finset.card_le_four
    cases x with
    | r j => rcases hr j hx with rfl | rfl <;> simp
    | sr j =>
      rcases hr (j - i) (by rw [← DihedralGroup.sr_mul_sr]; exact E.mul_mem hi hx) with h | h
      · rw [sub_eq_zero.mp h]
        simp
      · rw [sub_eq_iff_eq_add.mp h, add_comm]
        simp
  · push Not at hs
    refine (hle {DihedralGroup.r 0, DihedralGroup.r (m : ZMod (2 * m))} fun x hx => ?_).trans
      (Finset.card_le_two.trans (by norm_num))
    cases x with
    | r j => rcases hr j hx with rfl | rfl <;> simp
    | sr j => exact absurd hx (hs j)

end CFSG.Quasithin
