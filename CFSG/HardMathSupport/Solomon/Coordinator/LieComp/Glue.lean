module

public import CFSG.Open.Defs
import CFSG.LocalAnalysis.ComponentClassification.LocalComponents

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.Open

theorem component_mem_named_factors {G : Type*} [Group G] [Finite G] {C : Subgroup G}
    {ι : Type*} [Finite ι] (F : ι → Subgroup G) (hF : ∀ i, IsComponentOf (F i) C)
    (hperf : ∀ P : Subgroup G, P ≤ C → commutator ↥P = ⊤ → P ≤ ⨆ i, F i)
    {K : Subgroup G} (hK : IsComponentOf K C) : ∃ i, K = F i := by
  by_contra hcon
  push Not at hcon
  have hKle : K ≤ ⨆ i, F i := hperf K hK.1 hK.2.2.1
  have hcent : (⨆ i, F i) ≤ Subgroup.centralizer (K : Set G) := by
    refine iSup_le fun i y hy => ?_
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    exact mul_comm_of_components_ne_crit hK (hF i) (hcon i) hk hy
  have hcomm : ∀ a b : ↥K, a * b = b * a := by
    intro a b
    have hb : (b : G) ∈ Subgroup.centralizer (K : Set G) := hcent (hKle b.2)
    rw [Subgroup.mem_centralizer_iff] at hb
    exact Subtype.ext (hb a a.2)
  have : Group.IsSolvable ↥K := _root_.Group.isSolvable_of_comm hcomm
  exact false_of_quasisimple_of_solvable hK.2.2 inferInstance

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
