module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec11L114_pair_mem {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    {x : G} : x ∈ zpowers a ⊔ zpowers b ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  constructor
  · intro hx
    have hcomm : ∀ u ∈ zpowers a, ∀ v ∈ zpowers b, u * v = v * u := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact (Commute.zpow_zpow (show Commute a b from hab) m n).eq
    obtain ⟨u, hu, v, hv, rfl⟩ := LocalAnalysis.RankThreeTheoremC.u3l42_decomp hcomm hx
    rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self ha hu with h1 | h1 <;> rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self hb hv with h2 | h2
    · left
      rw [h1, h2, mul_one]
    · right; right; left
      rw [h1, h2, one_mul]
    · right; left
      rw [h1, h2, mul_one]
    · right; right; right
      rw [h1, h2]
  · rintro (h | h | h | h)
    · rw [h]
      exact one_mem _
    · rw [h]
      exact Subgroup.mem_sup_left (mem_zpowers _)
    · rw [h]
      exact Subgroup.mem_sup_right (mem_zpowers _)
    · rw [h]
      exact mul_mem (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))

end CFSG.OddStandard.SmallF3.Omega
