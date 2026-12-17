module

public import CFSG.LocalAnalysis.SeitzReduction.E7PilotNeighbourLevi
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointSchreier
import CFSG.Mathlib.Algebra.Field.ZMod

public section

set_option linter.unusedSectionVars false

namespace CFSG.SeitzReduction.E7Pilot

open Subgroup CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.SeitzReduction.EPilot
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.ComponentClassification.CatalogueBOrthogonalPointSchreier
  (orthogonal_geometry_classical_model_Schreier)

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem statedClassicalModel_perpLevi_E7 {f : ℕ} (hK : Nat.card K = 2 ^ f) :
    CFSG.Assembly.LowTwoRank.StatedClassicalModel (perpLevi .E7 K) .POmegaPlus 6 2 f :=
  ComponentClassification.RankTwoExceptional.E7Sec8.statedClassicalModel_of_lieModel_POmegaPlus (lieModel_perpLevi_E7 hK)

theorem isSolvable_outer_perpLevi_E7 : Group.IsSolvable (Outer (perpLevi .E7 K)) := by
  obtain ⟨f, hK⟩ := orthMinus_card_eq_two_pow (F := K)
  exact (orthogonal_geometry_classical_model_Schreier .POmegaPlus (Or.inr (Or.inl rfl))
    (statedClassicalModel_perpLevi_E7 hK)).2.2

end CFSG.SeitzReduction.E7Pilot
