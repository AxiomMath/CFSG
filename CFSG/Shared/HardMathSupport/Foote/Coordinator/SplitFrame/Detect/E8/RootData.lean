module

public import CFSG.LocalAnalysis.SeitzReduction.LongRootPairsRoots
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.E8.RootData
import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Opposite

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8.ActionAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.SeitzReduction
open Heis
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem commute_theta {γ : Fin Tag.E8.rank → ℤ} (hγ : γ ∈ rootFinset .E8) (hγ0 : γ 7 = 0)
    (t c : K) : Commute (pinnedX .E8 K γ t) (pinnedX .E8 K (highRoot .E8) c) := by
  obtain ⟨hne, hne'⟩ := theta_ne_of_deg γ hγ (Or.inl hγ0)
  have hnil : commPairs .E8 theta γ = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun p hp =>
      commCandidates_theta_data γ hγ (Or.inl hγ0) p (mem_commPairs.1 hp).1
        (mem_rootFinset.2 (mem_commPairs.1 hp).2)
  exact (commute_pinnedX_of_commPairs_nil .E8 K (mem_rootFinset.1 theta_mem)
    (mem_rootFinset.1 hγ) hne hne' hnil c t).symm

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8.ActionAux

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8.L5
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.SeitzReduction
open Heis
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem commute_Uθ_rootSubgroup (K : Type) [Field K] {β : Fin Tag.E8.rank → ℤ} (hβ : IsRoot Tag.E8 β)
    (hd : β 7 = 0 ∨ β 7 = 1) (s t : K) :
    Commute (pinnedX Tag.E8 K (highRoot Tag.E8) s) (pinnedX Tag.E8 K β t) := by
  rw [← theta_eq]
  obtain ⟨hne, hne'⟩ := theta_ne_of_deg β (mem_rootFinset.2 hβ) hd
  refine Heis.commute_pinnedX_of_commPairs_nil Tag.E8 K (mem_rootFinset.1 theta_mem) hβ hne hne'
    ?_ s t
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  rw [mem_commPairs] at hp
  exact commCandidates_theta_data β (mem_rootFinset.2 hβ) hd p hp.1 (mem_rootFinset.2 hp.2)

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8.L5
