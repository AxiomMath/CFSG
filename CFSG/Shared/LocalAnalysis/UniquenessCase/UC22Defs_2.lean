module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting
import CFSG.SignalizerFunctorTheorem.Nonsolvable.SolComponent.Radical

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps86
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Fstar)
open CFSG.Open (genFittingFStar)
variable {G : Type} [Group G] [Finite G]

public theorem centralizer_fstar_le (Y : Subgroup G) :
    Y ⊓ Subgroup.centralizer (Fstar Y : Set G) ≤ Fstar Y := by
  intro x hx
  have hy : (⟨x, hx.1⟩ : ↥Y) ∈ Subgroup.centralizer (genFittingFStar ↥Y : Set ↥Y) := by
    rw [Subgroup.mem_centralizer_iff]
    intro u hu
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hx.2 (u : G) ⟨u, hu, rfl⟩)
  exact ⟨_, CFSG.ComponentClassification.GeneralizedFitting.centralizer_le ↥Y hy, rfl⟩

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps86

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem uc22p20a_le_normalizer_oinf (H : Subgroup G) : H ≤ normalizer (OInf H : Set G) := by
  have hle : OInf H ≤ H := Subgroup.map_subtype_le _
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hle]
  have h : (OInf H).subgroupOf H = CFSG.solvableRadical ↥H := by
    unfold OInf
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  rw [h]
  exact CFSG.SignalizerFunctorTheorem.Nonsolvable.instNormalSolvableRadical

end CFSG.LocalAnalysis.UniquenessCase.UC22
