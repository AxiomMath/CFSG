module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Blueprint.SourceBinaryGolayCode
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Lattice_2

public section

namespace CFSG.Quasithin

open CFSG.Open
open scoped Pointwise

namespace G11

namespace G118

variable {G : Type*} [Group G]

theorem exists_complement_of_isElemTwo [Finite G] {E F : Subgroup G}
    (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hsq : ∀ a ∈ E, a * a = 1) (hFE : F ≤ E) :
    ∃ C : Subgroup G, C ≤ E ∧ C ⊓ F = ⊥ ∧ C ⊔ F = E := by
  obtain ⟨C, ⟨hCE, hCF⟩, hmax⟩ :=
    exists_max_card (fun C : Subgroup G => C ≤ E ∧ C ⊓ F = ⊥) ⟨bot_le, bot_inf_eq F⟩
  refine ⟨C, hCE, hCF, ?_⟩
  by_contra hne
  obtain ⟨e, heE, heCF⟩ : ∃ e ∈ E, e ∉ C ⊔ F := by
    by_contra h
    push Not at h
    exact hne (le_antisymm (sup_le hCE hFE) h)
  have he2 : e * e = 1 := hsq e heE
  have hZE : Subgroup.zpowers e ≤ E := Subgroup.zpowers_le.mpr heE
  have hcomm' : ∀ a ∈ C, ∀ b ∈ Subgroup.zpowers e, a * b = b * a := fun a ha b hb =>
    hcomm a (hCE ha) b (hZE hb)
  have hC'E : C ⊔ Subgroup.zpowers e ≤ E := sup_le hCE hZE
  have hC'F : (C ⊔ Subgroup.zpowers e) ⊓ F = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨c, hc, b, hb, rfl⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hcomm' hx1
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
    · have h1 : e ^ (2 * n) = 1 := by
        rw [zpow_mul]
        have : e ^ (2 : ℤ) = 1 := by simpa [pow_two] using he2
        rw [this, one_zpow]
      rw [h1, mul_one] at hx2 ⊢
      have : c ∈ C ⊓ F := ⟨hc, hx2⟩
      rw [hCF] at this
      exact this
    · exfalso
      have h1 : e ^ (2 * n + 1) = e := by
        rw [zpow_add_one, zpow_mul]
        have : e ^ (2 : ℤ) = 1 := by simpa [pow_two] using he2
        rw [this, one_zpow, one_mul]
      rw [h1] at hx2
      apply heCF
      have : e = c⁻¹ * (c * e) := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left hc))
        (Subgroup.mem_sup_right hx2)
  have hcard : Nat.card (C ⊔ Subgroup.zpowers e : Subgroup G) ≤ Nat.card C :=
    hmax _ ⟨hC'E, hC'F⟩
  have hEq : C = C ⊔ Subgroup.zpowers e := Subgroup.eq_of_le_of_card_ge le_sup_left hcard
  apply heCF
  have hmem : e ∈ C ⊔ Subgroup.zpowers e := Subgroup.mem_sup_right (Subgroup.mem_zpowers e)
  rw [← hEq] at hmem
  exact Subgroup.mem_sup_left hmem

end G118

end G11

end CFSG.Quasithin
