module

public import CFSG.LocalAnalysis.StandardType.GGTableBExcTwoRank
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Order.Hom.PowersetCard

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace TableBExcTwo

theorem ggBstarBound_of_card_le {p r m : ℕ} (hp : 1 < p) {R : Type} [Group R]
    (h : ∀ E : Subgroup (MulAut R), IsElemAbelian p E → Nat.card E ≤ p ^ m) (hrm : m < r + 2)
    (I : Set (MulAut R)) : GGBstarBound p r R I := by
  intro Eb Eh _ _ hr _ _ hEh hcard
  exfalso
  have h1 : p ^ (r + 2) ≤ p ^ m :=
    calc p ^ (r + 2) = p ^ 2 * p ^ r := by ring
      _ ≤ p ^ 2 * Nat.card Eb := Nat.mul_le_mul_left _ hr
      _ ≤ Nat.card Eh := hcard
      _ ≤ p ^ m := h Eh hEh
  have := (Nat.pow_le_pow_iff_right hp).mp h1
  omega

variable
  {τ : Tag} {K : Type} [Field K] [Finite K]

theorem mem_range_conj_recipe (hτ : τ = .E7 ∨ τ = .E8) (hK : Nat.card K = 2)
    (φ : MulAut (TableBExc.RecipeGroup τ K)) :
    φ ∈ (MulAut.conj : TableBExc.RecipeGroup τ K →* MulAut (TableBExc.RecipeGroup τ K)).range :=
  mulAut_mem_range_conj_of_equiv (TableBExc.recipeEquiv τ K) (ExcRootAs.mem_range_conj_adjoint_E7_E8 hτ hK) φ

theorem card_le_mulAut_E7 (hK : Nat.card K = 2)
    {E : Subgroup (MulAut (TableBExc.RecipeGroup .E7 K))} (hE : IsElemAbelian 3 E) :
    Nat.card E ≤ 3 ^ 7 := by
  have := TableBExc.finite_recipeGroup .E7 K
  obtain ⟨A, hA, hAc⟩ := TableBSymp.exists_of_subset_inn (TableBExc.center_recipeGroup_eq_bot .E7 K)
    (fun φ _ => mem_range_conj_recipe (Or.inl rfl) hK φ) hE
  rw [← hAc]
  exact card_le_recipe_E7 hK hA

theorem card_le_mulAut_E8 (hK : Nat.card K = 2)
    {E : Subgroup (MulAut (TableBExc.RecipeGroup .E8 K))} (hE : IsElemAbelian 3 E) :
    Nat.card E ≤ 3 ^ 8 := by
  have := TableBExc.finite_recipeGroup .E8 K
  obtain ⟨A, hA, hAc⟩ := TableBSymp.exists_of_subset_inn (TableBExc.center_recipeGroup_eq_bot .E8 K)
    (fun φ _ => mem_range_conj_recipe (Or.inr rfl) hK φ) hE
  rw [← hAc]
  exact card_le_recipe_E8 hK hA

theorem ggBstarBound_E7Two (hK : Nat.card K = 2) (I : Set (MulAut (TableBExc.RecipeGroup .E7 K))) :
    GGBstarBound 3 6 (TableBExc.RecipeGroup .E7 K) I :=
  ggBstarBound_of_card_le (m := 7) (by norm_num) (fun _ hE => card_le_mulAut_E7 hK hE)
    (by norm_num) I

theorem ggBstarBound_E8Two (hK : Nat.card K = 2) (I : Set (MulAut (TableBExc.RecipeGroup .E8 K))) :
    GGBstarBound 3 7 (TableBExc.RecipeGroup .E8 K) I :=
  ggBstarBound_of_card_le (m := 8) (by norm_num) (fun _ hE => card_le_mulAut_E8 hK hE)
    (by norm_num) I

end TableBExcTwo

end CFSG.StandardType
