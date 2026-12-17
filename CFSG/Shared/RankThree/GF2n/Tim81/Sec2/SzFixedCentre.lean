module

public import CFSG.LieType.Ree.SuzukiUnipotentStructure
import CFSG.CGT.Timmesfeld75.WCBasic
import CFSG.RankThree.GF2n.Tim81.Sec2.SzFixedCentre

namespace CFSG.RankThree.GF2n.Tim81.Sec2
open CFSG.CGT.Timmesfeld75
open CFSG.Blueprint
open CFSG.LieType.Ree
open scoped MatrixGroups
variable {a : ℕ} {K : Type} [Field K] [CharP K 2] [Fintype K]

omit [CharP K 2] in
public theorem suzukiB_le_normalizer_suzukiZ0 (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    suzukiB a K ≤ Subgroup.normalizer (suzukiZ0 a K : Set ↥(suzukiGroup a K)) := by
  have hU : suzukiU a K ≤ Subgroup.centralizer (suzukiZ0 a K : Set ↥(suzukiGroup a K)) := by
    intro u hu
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    exact suzukiZ0_comm_suzukiU hK hz hu
  have hT : suzukiT a K ≤ Subgroup.normalizer (suzukiZ0 a K : Set ↥(suzukiGroup a K)) := by
    intro d hd
    obtain ⟨l, rfl⟩ := mem_suzukiT_iff.1 hd
    rw [mem_normalizer_iff_conjSubgroup_eq]
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨v, rfl⟩ := (mem_suzukiZ0_iff hK).1 hz
      change suzukiDElt a K l * suzukiSElt a K 0 v * (suzukiDElt a K l)⁻¹ ∈ suzukiZ0 a K
      rw [suzukiDElt_conj' hK]
      exact (mem_suzukiZ0_iff hK).mpr
        ⟨((↑l⁻¹ : K) ^ (2 ^ (a + 1) + 1)) * v, by simp⟩
    · rw [Stroth80.natCard_conjSubgroup]
  exact sup_le (hU.trans (Subgroup.centralizer_le_normalizer
    (G := ↥(suzukiGroup a K)) (suzukiZ0 a K : Set _))) hT

end CFSG.RankThree.GF2n.Tim81.Sec2
