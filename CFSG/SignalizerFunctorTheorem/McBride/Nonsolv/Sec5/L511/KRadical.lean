module

public import CFSG.SignalizerFunctorTheorem.McBride.Prelim.KGroup
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

open CFSG.SignalizerFunctorTheorem.Nonsolvable CFSG.SignalizerFunctorTheorem.McBride

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511

variable {G : Type*} [Group G]

variable [Finite G]

theorem kOf_le_kOf_of_isSubnormal {X H : Subgroup G} (hHX : H ≤ X)
    (hH : (H.subgroupOf X).IsSubnormal) : kOf H ≤ kOf X := by
  let e := Subgroup.subgroupOfEquivOfLe hHX
  have h3 : (oStar ↥(H.subgroupOf X)).map e.toMonoidHom = oStar ↥H := oStar_map_mulEquiv e
  have hcomp : H.subtype.comp e.toMonoidHom = X.subtype.comp (H.subgroupOf X).subtype := rfl
  have h4 := Subgroup.map_mono (f := X.subtype) (oStar_map_subtype_le_oStar hH)
  calc kOf H = ((oStar ↥(H.subgroupOf X)).map e.toMonoidHom).map H.subtype := by rw [h3]; rfl
    _ = (oStar ↥(H.subgroupOf X)).map (H.subtype.comp e.toMonoidHom) := by
        rw [Subgroup.map_map]
    _ = ((oStar ↥(H.subgroupOf X)).map (H.subgroupOf X).subtype).map X.subtype := by
        rw [hcomp, ← Subgroup.map_map]
    _ ≤ kOf X := h4

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511
