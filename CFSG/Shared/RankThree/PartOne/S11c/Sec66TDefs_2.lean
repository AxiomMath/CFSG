module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.RankThree.PartOne.S11c.Sec66TDefs

namespace CFSG.RankThree.PartOne.FOC
open Subgroup
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.RankThree.PartOne.Sec66T (fixSub innerAut)

public theorem mem_innerAut_of_not_dvd_outer {T : Type} [Group T] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ Nat.card (Outer T)) {β : MulAut T} (hβ : β ^ p = 1) : β ∈ innerAut T := by
  have h1 : (QuotientGroup.mk β : Outer T) ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, hβ, QuotientGroup.mk_one]
  have h2 : orderOf (QuotientGroup.mk β : Outer T) ∣ p := orderOf_dvd_of_pow_eq_one h1
  rcases (Nat.dvd_prime hp).mp h2 with h | h
  · have h3 : β ∈ inner T := (QuotientGroup.eq_one_iff β).mp (orderOf_eq_one_iff.mp h)
    exact h3
  · exact absurd (h ▸ orderOf_dvd_natCard _) hnd

end CFSG.RankThree.PartOne.FOC
