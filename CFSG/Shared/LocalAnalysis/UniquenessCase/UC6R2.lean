module

public import CFSG.LocalAnalysis.UniquenessCase.UC6R2
import CFSG.Adapters.LieModelSimple
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem w183four24_simple_nonab_of_shape {X : Type} [Group X]
    (h : IsL2 X 2 ∨ IsU3 X 2) :
    IsSimpleGroup X ∧ ∃ a b : X, a * b ≠ b * a := by
  rcases h with h2 | h3
  · have hs := CFSG.Blueprint.LieModel.isSimpleGroup_of_mem_classicalTags (by decide) h2
    exact ⟨hs, w183fourbig_nonab_of_simple_of_card hs (wcgapsl_card_of_isL2 h2)
      (by norm_num)⟩
  · have hs := CFSG.Blueprint.LieModel.isSimpleGroup_of_mem_classicalTags (by decide) h3
    exact ⟨hs, w183fourbig_nonab_of_simple_of_card hs (w183_card_isU3_two h3)
      (by norm_num)⟩

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inducesTransposition_map_subtype {H : Subgroup G} {L : Subgroup ↥H} {t : ↥H}
    (h : UC6.InducesTransposition t L) :
    UC6.InducesTransposition (t : G) (L.map H.subtype) := by
  obtain ⟨ht, e, τ, hτ, he⟩ := h
  have ht' : (t : G) ∈ Subgroup.normalizer (L.map H.subtype : Set G) :=
    map_subtype_normalizer_le L (Subgroup.mem_map.mpr ⟨t, ht, rfl⟩)
  let eL := Subgroup.equivMapOfInjective L H.subtype H.subtype_injective
  refine ⟨ht', eL.symm.trans e, τ, hτ, fun x => ?_⟩
  have hx : UC6.conjOn (L.map H.subtype) ht' x = eL (UC6.conjOn L ht (eL.symm x)) := by
    rw [conjOn_map_subtype_apply L ht ht' (eL.symm x), MulEquiv.apply_symm_apply]
  rw [hx]
  simpa only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] using he (eL.symm x)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inducesGraphField_map_subtype {H : Subgroup G} {L : Subgroup ↥H} {t : ↥H}
    (h : UC6.InducesGraphField t L) :
    UC6.InducesGraphField (t : G) (L.map H.subtype) := by
  obtain ⟨ht, hauto⟩ := h
  have ht' : (t : G) ∈ Subgroup.normalizer (L.map H.subtype : Set G) :=
    map_subtype_normalizer_le L (Subgroup.mem_map.mpr ⟨t, ht, rfl⟩)
  refine ⟨ht', ?_⟩
  have hconj : UC6.conjOn (L.map H.subtype) ht' =
      (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm.trans
        ((UC6.conjOn L ht).trans (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective)) := by
    apply MulEquiv.ext
    intro x
    calc UC6.conjOn (L.map H.subtype) ht' x
        = UC6.conjOn (L.map H.subtype) ht'
            ((Subgroup.equivMapOfInjective L H.subtype H.subtype_injective)
              ((Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm x)) := by
          rw [MulEquiv.apply_symm_apply]
      _ = (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective)
            (UC6.conjOn L ht ((Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm x)) :=
          (conjOn_map_subtype_apply L ht ht' _).symm
      _ = ((Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm.trans
            ((UC6.conjOn L ht).trans
              (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective))) x := by
          rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  rw [hconj]
  exact isGraphFieldAut_conj (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective) hauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
