module

public import CFSG.GH74.GLS.Classes
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall
public import CFSG.LocalAnalysis.StandardType.ChevTwoMarking
public import CFSG.Adapters.StatedPSLTwoSeven
public import CFSG.Adapters.StatedPSLTwoNine
import CFSG.Shared.Adapters.StatedPSLTwoNine
import CFSG.Shared.Adapters.StatedPSLTwoSeven
import CFSG.Shared.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms_2

public section

namespace CFSG.ComponentClassification.GS82PumpInputs.SporChev2

open CFSG Blueprint Assembly.LowTwoRank

variable {X : Type} [Group X] {τ : StatedLieTag} {n p f : ℕ}

theorem inChev2_of_tuple_five (hL : LieModel X τ n p f)
    (ht : (τ, n, p, f) = (.PSL, 2, 5, 1)) : GH74.GLS.InChev2 X := by
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
  exact inChev2_of_lieModel_psl_two_five hL

theorem inChev2_of_tuple_seven (hL : LieModel X τ n p f) (ht : (τ, n, p, f) = (.PSL, 2, 7, 1)) :
    GH74.GLS.InChev2 X := by
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
  exact inChev2_of_lieModel_psl_two_seven hL

theorem inChev2_of_tuple_nine (hL : LieModel X τ n p f) (ht : (τ, n, p, f) = (.PSL, 2, 3, 2)) :
    GH74.GLS.InChev2 X := by
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
  exact inChev2_of_lieModel_psl_two_nine hL

end CFSG.ComponentClassification.GS82PumpInputs.SporChev2
