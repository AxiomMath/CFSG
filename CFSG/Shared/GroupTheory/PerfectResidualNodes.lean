module

public import CFSG.Foundations.Basic
import CFSG.GroupTheory.PerfectResidualNodes

namespace CFSG.RankThree.PartTwo.Sec6
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_residual (X : Subgroup G) :
    X ≤ Subgroup.normalizer (inSubgroup perfectResidual X : Set G) :=
  Subgroup.le_normalizer.trans
    (Holt.General.NoRelevant.normalizer_le_normalizer_map _)

end CFSG.RankThree.PartTwo.Sec6

namespace CFSG.Quasithin.H13.S125KG
variable {G : Type} {H : Type} [Group G] [Group H]

public theorem map_inSubgroup_perfectResidual [Finite G] [Finite H] (f : G →* H) (Y : Subgroup G) :
    (CFSG.inSubgroup CFSG.perfectResidual Y).map f =
      CFSG.inSubgroup CFSG.perfectResidual (Y.map f) := by
  have h := (CFSG.perfect_residual_transport (f.comp Y.subtype)).1
  have hr : (f.comp Y.subtype).range = Y.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [hr] at h
  show ((CFSG.perfectResidual ↥Y).map Y.subtype).map f =
    (CFSG.perfectResidual ↥(Y.map f)).map (Y.map f).subtype
  rw [Subgroup.map_map, h]

end CFSG.Quasithin.H13.S125KG
