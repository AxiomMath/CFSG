module

public import CFSG.ClassicalInvolution.Q3.TL3T10
import CFSG.Mathlib.Data.Finset.Card

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Q3.TC.Thin
variable {G : Type} [Group G] [Finite G] {P : Set (Subgroup G)} (I : AEIdent P 5)

omit [Finite G] in
public theorem pc_same_set {L L' : Subgroup G} (hL : L ∈ P) (hL' : L' ∈ P)
    {α β : Finset (Fin 5)} {hα : α.card = 4} {hβ : β.card = 4} {b c : Bool}
    (hlab : (L.subgroupOf (pSpan P)).map I.φ = AE.memBar α hα b)
    (hlab' : (L'.subgroupOf (pSpan P)).map I.φ = AE.memBar β hβ c)
    (hc : Commutes L L') : α = β := by
  by_contra hne
  apply pc_not_disjoint hα hβ
  refine AE.disjoint_of_zBar_comm (h := hα) (h' := hβ) hne (c := c) fun y hy => ?_
  have hz : AE.zBar α hα ∈ (L.subgroupOf (pSpan P)).map I.φ := by
    rw [hlab]
    exact AE.zBar_mem_memBar α hα b
  have hy' : y ∈ (L'.subgroupOf (pSpan P)).map I.φ := by
    rw [hlab']
    exact hy
  obtain ⟨l, hl, hlz⟩ := I.exists_of_mem_map hL hz
  obtain ⟨l', hl', hly⟩ := I.exists_of_mem_map hL' hy'
  rw [← hlz, ← hly, ← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (hc l hl l' hl')

end CFSG.ClassicalInvolution.Q3.Sec13
