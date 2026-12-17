module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDiscPf5Core
import CFSG.ClassicalInvolution.Asc77.AscAETSecViol

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.ThmE
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected
open CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.Q3NL
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDisc
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {w : G}

public theorem hullpf_mem_USet_hullFam (hΩ : HypOmegaGen Ω) (hc2 : IsPGroup 2 (Subgroup.zpowers w))
    {J P U : Subgroup G} (hJ : J ∈ tqMembers3 Ω w) (hP : IsSylow2In P (TwinADescent.coreAt w J))
    (hUP : U ≤ P) (hcyc : IsCyclic ↥U) (hidx : U.relIndex P = 2) :
    ((U.subgroupOf (Subgroup.centralizer ({w} : Set G))).subgroupOf (coreHull Ω w)) ∈
      USet (hullFam Ω w) := by
  have hcore : TwinADescent.coreAt w J ∈ TwinADescent.coreFamily Ω w :=
    TwinADescent.coreAt_mem_coreFamily hJ
  have hU1 : U.subgroupOf (Subgroup.centralizer ({w} : Set G)) ∈
      USet (restrictFamily (TwinADescent.coreFamily Ω w) (Subgroup.centralizer ({w} : Set G))) :=
    CFSG.ClassicalInvolution.Asc77.AscAET.mem_USet_restrict_of_sylow hcore
      (TwinADescent.coreAt_le_centralizer w J) hP hUP hcyc hidx
  exact Perp23.Three.mem_USet_restrict_of_le_free (TwinADescent.hypOmegaGen_coreFamily hΩ hc2) hU1
    (subgroupOf_mem_restrictFamily hcore (TwinADescent.coreAt_le_centralizer w J))
    (le_coreHull hJ) (Subgroup.subgroupOf_mono _ (hUP.trans hP.1))

end CFSG.CGT.PushingUpLit.SolKNA.R4.ThmE
