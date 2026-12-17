module

public import CFSG.LocalAnalysis.ComponentClassification.RestrictedSporSmall
public import CFSG.LocalAnalysis.ComponentClassification.RestrictedSporInputs
public import CFSG.Sporadic.Schreier.J4SOutOdd

public section

namespace CFSG.ComponentClassification.RestrictedStd.Spor

open CFSG Subgroup CFSG.Blueprint CFSG.ComponentClassification.OuterAutomorphisms

theorem sporadicCase_J4_of_inputs (hin : J4NoComponentsInput) : SporadicCase .J4 := by
  refine sporadicCase_of_comps (fun G _ _ hG t ht B hB => absurd hB (hin G hG t ht B))
    (fun G _ _ _ _ ⟨e⟩ α hα2 hα => ?_)
  exfalso
  have eJ : G ≃* Sporadic.J4.J := e.trans (Sporadic.J4.seedEquiv Sporadic.J4.j4Facts.mat)
  have hcard : Nat.card (Outer G) = Nat.card (Outer Sporadic.J4.J) := by
    have h := @RankThree.PartOne.card_outer_eq_of_mulEquiv G Sporadic.J4.J _
      (Subgroup.toGroup Sporadic.J4.J) eJ
    exact h
  have hodd : Odd (Nat.card (Outer G)) := by
    rw [hcard]
    exact Sporadic.J4Schreier.CTU_J4_outer_automorphism_group_odd_order
  exact hα (mem_inner_of_odd_card_outer hodd hα2)

end CFSG.ComponentClassification.RestrictedStd.Spor
