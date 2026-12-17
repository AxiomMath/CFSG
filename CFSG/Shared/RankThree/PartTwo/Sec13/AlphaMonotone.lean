module

public import CFSG.RankThree.LocalRank.ThetaPlaneAlpha
import CFSG.RankThree.PartTwo.Sec13.AlphaMonotone

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {M : Type*} [Group M] [Finite M]

public theorem thetaAlpha_ne_bot_of_le {B N X : Subgroup M} (hBN : B ≤ N) (hNX : N ≤ X)
    (hN : (N.subgroupOf X).Normal) (h : thetaAlpha 3 (B.subgroupOf N) ≠ ⊥) :
    thetaAlpha 3 (B.subgroupOf X) ≠ ⊥ := by
  refine thetaAlpha_ne_bot_of_subgroupOf hN (fun x hx => Subgroup.mem_subgroupOf.mpr
    (hBN (Subgroup.mem_subgroupOf.mp hx))) ?_
  let e : (N.subgroupOf X) ≃* N := Subgroup.subgroupOfEquivOfLe hNX
  have he : ((B.subgroupOf X).subgroupOf (N.subgroupOf X)).map e.toMonoidHom =
      B.subgroupOf N := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp
        (Subgroup.mem_subgroupOf.mp hz))
    · intro hy
      refine ⟨e.symm y, Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mpr ?_), by simp⟩
      exact Subgroup.mem_subgroupOf.mp hy
  intro hbot
  apply h
  rw [← he, ← thetaAlpha_map_equiv Nat.prime_three, hbot, Subgroup.map_bot]

end CFSG.RankThree.PartTwo.Sec13
