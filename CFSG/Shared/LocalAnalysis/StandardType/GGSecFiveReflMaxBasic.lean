module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveJoinPrimed
import CFSG.LocalAnalysis.StandardType.GGSecFiveReflMaxBasic
import CFSG.Mathlib.GroupTheory.Coxeter.Basic

namespace CFSG.StandardType
variable {G : Type} [Group G] [Finite G] {p : ℕ} {B : Subgroup G} {Bs : Subgroup G} {x : G} {L : Subgroup G} {D : Subgroup G} {J : Subgroup G} {𝒦 : Finset (Subgroup G)}

public theorem GGSecFiveRouteCfg.reflGenerated_ggAInf (hR : GGSecFiveRouteCfg p B Bs x L D J 𝒦)
    {ι : Type} {M : CoxeterMatrix ι} {e : M.Group ≃* ↥(ggAutomizerJoin L Bs 𝒦)}
    (hP : GGCoxeterPres p (ggAutomizerJoin L Bs 𝒦) M e) :
    GGReflGenerated p (ggAInf p B Bs x L D J) := by
  have hgen := closure_range_simple_eq (A := ggAutomizerJoin L Bs 𝒦) (M := M) (e := e)
  have hAle : ggAutomizerJoin L Bs 𝒦 ≤
      Subgroup.closure {φ | φ ∈ ggAInf p B Bs x L D J ∧ GGIsReflection p φ} := by
    rw [← hgen]
    refine (Subgroup.closure_le _).mpr fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact Subgroup.subset_closure
      ⟨GGNbrSet.automizerJoin_le_ggAInf hR.2.2.2.1 (e (M.simple i)).2, hP.2 i⟩
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr fun φ hφ => hφ.1)
  rw [ggAInf]
  refine sup_le ?_ (iSup_le fun y => iSup_le fun K => iSup_le fun hN => ?_)
  · exact le_sup_left.trans hAle
  · rw [hR.2.1 y K hN]
    exact (Subgroup.closure_le _).mpr fun φ hφ =>
      Subgroup.subset_closure ⟨ggAutomizer_le_ggAInf_of_nbr hN hφ.1, hφ.2⟩

end CFSG.StandardType
