module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.LinearAlgebra.LinearGroups.Perfect
import CFSG.Mathlib.GroupTheory.IsPerfect

namespace CFSG.GH74.GLS.IVK.Proofs2.Lemma31g
open Subgroup
open scoped commutatorElement
variable {F₂ : Type} [Field F₂]

omit [Field F₂] in
public theorem sl2_normal {F : Type} [Field F] [Finite F] (hF : 4 ≤ Nat.card F)
    (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [N.Normal] :
    N ≤ Subgroup.center _ ∨ N = ⊤ := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := 4)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hF)
  exact normal_le_center_or_eq_top' (CFSG.LinearGroups.special_linear_dimension_two_perfect ⟨s, hs⟩)
    (Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF) N

end CFSG.GH74.GLS.IVK.Proofs2.Lemma31g
