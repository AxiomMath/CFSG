module

public import CFSG.GroupTheory.LocalCores.PrimeSetCore
public import CFSG.Foundations.Basic

public section

namespace CFSG.EvenSporadicStandard.RuStd.S2.Close

theorem orderOf_mk_oddCore_eq_two {X : Type*} [Group X] [Finite X] {t : X} (ht : orderOf t = 2) :
    orderOf (QuotientGroup.mk t : X ⧸ CFSG.oddCore X) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht2 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow, ht2, QuotientGroup.mk_one]
  · intro h
    have hdvd := Subgroup.orderOf_dvd_natCard _ ((QuotientGroup.eq_one_iff t).1 h)
    rw [ht] at hdvd
    exact (Nat.not_even_iff_odd.2 (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X)) (even_iff_two_dvd.2 hdvd)

end CFSG.EvenSporadicStandard.RuStd.S2.Close
