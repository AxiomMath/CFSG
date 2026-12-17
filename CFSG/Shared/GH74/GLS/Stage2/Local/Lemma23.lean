module

public import CFSG.GH74.GLS.Stage2.Local.Defs
import CFSG.GH74.GLS.Stage2.Local.Lemma23
import CFSG.GroupTheory.Fitting.CharacteristicP

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.ResD
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage2.Local
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {z : G}

public theorem z_mem_LC {S : Subgroup G} {q : ℕ} {L₁ L₂ : Subgroup (CentralizerBar z)}
    (hP : Stage1Pair G z S q L₁ L₂) (hz : orderOf z = 2) : z ∈ LC z := by
  have hc := toBar_z_mem_center z
  have h1 : toBar z ⟨z, mem_Cen_self z⟩ ∈ generalizedFitting (CentralizerBar z) := by
    refine CFSG.centralizer_generalizedFitting_le (CentralizerBar z) ?_
    rw [Subgroup.mem_centralizer_iff]
    intro f _
    exact Subgroup.mem_center_iff.mp hc f
  rw [hP.fitting] at h1
  exact mem_LC_of_toBar_mem z (mem_Cen_self z) ⟨1, by simpa using hz⟩ h1

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.ResD
