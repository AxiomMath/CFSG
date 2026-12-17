module

public import CFSG.RankThree.PartTwo.Sec21.Implications
import CFSG.RankThree.GroupTheory.ThetaQuotientTransport

namespace CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

public theorem not_mem_of_center_eq_bot {L : Subgroup G} {c : G}
    (hLc : L ≤ Subgroup.centralizer ({c} : Set G)) (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1)
    (hZ : Subgroup.center (lBar L) = ⊥) : c ∉ L := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hcL
  set c' : L := ⟨c, hcL⟩ with hc'
  have hcZ : (c' : lBar L) ∈ Subgroup.center (lBar L) := by
    rw [Subgroup.mem_center_iff]
    intro y
    induction y using QuotientGroup.induction_on with
    | H l =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (hLc l.2))
  rw [hZ, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hcZ
  have hord : orderOf (⟨c', hcZ⟩ : aschbacherSolvableCore 3 L) = 3 := by
    rw [Subgroup.orderOf_mk, hc', Subgroup.orderOf_mk]
    exact orderOf_eq_prime hc3 hc1
  exact three_not_dvd_card_aschbacherSolvableCore (hord ▸ orderOf_dvd_natCard _)

end CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof
