module

public import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec2.Thm211Aux
public import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec3.IntrDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

open CFSG.Open
open scoped commutatorElement

namespace CFSG.SignalizerFunctorTheorem.McBride.Near.Thm32

variable {Γ : Type*} [Group Γ]

theorem le_of_le_sup_of_inf_le {L Z R : Subgroup Γ} (hLZ : L ≤ Z)
    (hLR : L ≤ Subgroup.normalizer (R : Set Γ)) (hZR : Z ⊓ R ≤ L) (hZ : Z ≤ L ⊔ R) : Z ≤ L := by
  intro z hz
  obtain ⟨l, hl, r, hr, rfl⟩ := (mem_sup_iff_mul' hLR).mp (hZ hz)
  have hrZ : r ∈ Z ⊓ R := ⟨by
    have := mul_mem (inv_mem (hLZ hl)) hz
    simpa using this, hr⟩
  exact mul_mem hl (hZR hrZ)

theorem not_isSolvable_of_chief_bot {H K : Subgroup Γ} (hK : IsChiefFactorOf H K ⊥)
    (hnc : ∃ x ∈ K, ∃ y ∈ K, x * y ≠ y * x) : ¬ Group.IsSolvable ↥K := by
  intro hs
  have hK0 : K ≠ ⊥ := hK.2.2.1.ne'
  have : Nontrivial ↥K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK0
  have hlt : ⁅K, K⁆ < K := CFSG.commutator_lt_self_of_isSolvable K
  have hle1 : (⁅K, K⁆ : Subgroup Γ) ≤ K := by
    rw [← Subgroup.map_subtype_commutator]
    exact Subgroup.map_subtype_le _
  have hnor : H ≤ Subgroup.normalizer ((⁅K, K⁆ : Subgroup Γ) : Set Γ) := by
    have h1 := Holt.General.NoRelevant.normalizer_le_normalizer_map (commutator ↥K)
    rw [Subgroup.map_subtype_commutator] at h1
    exact hK.2.1.2.trans h1
  rcases hK.2.2.2 ⁅K, K⁆ ⟨hle1.trans hK.2.1.1, hnor⟩ bot_le hle1 with h | h
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    apply hxy
    have h1 : ⁅x, y⁆ ∈ (⁅K, K⁆ : Subgroup Γ) := Subgroup.commutator_mem_commutator hx hy
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  · exact hlt.ne h

section Pairs

variable {A X Y X₁ X₂ : Subgroup Γ}

theorem isDAIn_left_of_mem_iPairsY (hP : (X₁, X₂) ∈ iPairsY A X Y) : IsDAIn A X X₁ := hP.1.1

theorem isDAIn_right_of_mem_iPairsY (hP : (X₁, X₂) ∈ iPairsY A X Y) : IsDAIn A X X₂ := hP.1.2.1

theorem mem_iPairsY_of {Z₁ Z₂ : Subgroup Γ} (h1 : IsDAIn A X Z₁) (h2 : IsDAIn A X Z₂)
    (h3 : IsChiefFactorOf (Z₁ ⊔ cenIn X (A : Set Γ) ⊔ A) Z₁ Z₂)
    (h4 : secCenIn (Z₁ ⊔ cenIn X (A : Set Γ)) Z₁ Z₂ = Z₂) (h5 : Z₂ ⊓ cenIn X (A : Set Γ) = Y) :
    (Z₁, Z₂) ∈ iPairsY A X Y :=
  ⟨⟨h1, h2, h3, h4⟩, h5⟩

end Pairs

end CFSG.SignalizerFunctorTheorem.McBride.Near.Thm32
