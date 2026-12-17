module

public import CFSG.LieType.Ree.LargeReeInvolutionFusionWord
public import CFSG.Milestones.ASVolI.F4
import CFSG.LieType.Chevalley.LangRootRankOneTorus
import CFSG.Quasithin.Vol2.GoldschmidtF431TwoF4OctDefs

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.ASVolI.ChF.ExceptionalRoots
open CFSG.LieType.Ree
set_option linter.unusedSectionVars false

public theorem burnsideF4h_ree_reeFourSeed_eq (i : Fin 4) : reeFourSeed i = largeReeRoot i := by
  fin_cases i <;> rfl

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.ASVolI.ChF.ExceptionalRoots
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
open CFSG.LieType.Ree.LargeReeInvolution
open CFSG.Quasithin.H13.F431.TwoF4
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem burnsideF4h_ree_weylOne_mem : weylOne K ∈ reeGroup K a := by
  have h : weylOne K ∈ F4.reeGamma K a := (octR2 K a).2
  rw [burnsideF4h_ree_reeGroup_eq]
  exact h

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.ASVolI.ChF.ExceptionalRoots
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {tag : Tag} {K : Type} [Field K]

public theorem burnsideF4h_ree_absoluteRoot_le {α : Fin tag.rank → ℤ} (_hα : IsRoot tag α) :
    absoluteRoot tag K α ≤ rootSubgroup tag K α := by
  refine (Subgroup.closure_le _).2 ?_
  rintro e ⟨c, seed, word, actor, hfold, hact, he⟩
  have hactor : actor = (word.map fun i => weylElt tag K i 1).reverse.prod :=
    Units.ext (hact.trans (burnsideF4h_ree_weylWordOperator_eq word))
  have he' : e = actor * xUnit tag K seed c * actor⁻¹ := Units.ext he
  have h1 : xUnit tag K seed c ∈ rootSubgroup tag K (Pi.single seed 1) := by
    rw [← pinnedX_single]
    exact Subgroup.subset_closure ⟨c, rfl⟩
  have h2 := map_conj_prod_weylElt_rootSubgroup K word.reverse (isRoot_single tag seed)
  rw [wordProd_reverse_smul, hfold] at h2
  have h3 : e ∈ (rootSubgroup tag K (Pi.single seed 1)).map
      (MulAut.conj (word.reverse.map fun i => weylElt tag K i 1).prod).toMonoidHom := by
    refine ⟨xUnit tag K seed c, h1, ?_⟩
    rw [he', hactor, List.map_reverse]
    rfl
  rw [h2] at h3
  exact h3

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.ASVolI.ChF.ExceptionalRoots
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
open CFSG.LieType.Ree.LargeReeInvolution
open CFSG.Quasithin.H13.F431.TwoF4
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem burnsideF4h_ree_weylTwo_mem : weylTwo K ∈ reeGroup K a := by
  have h : weylTwo K ∈ F4.reeGamma K a := (octR1 K a).2
  rw [burnsideF4h_ree_reeGroup_eq]
  exact h

end CFSG.ASVolI
