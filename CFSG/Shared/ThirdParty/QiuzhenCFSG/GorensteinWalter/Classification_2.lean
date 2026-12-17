module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.GorensteinWalter
universe u

public theorem two_ne_zero_of_isOddPrimePower_card
    {K : Type u} [Field K] [Finite K]
    (hK : IsOddPrimePower (Nat.card K)) : (2 : K) ≠ 0 := by
  rcases hK with ⟨p, n, hp, hpOdd, _hn, hKcard⟩
  let : Fintype K := Fintype.ofFinite K
  let : Fact p.Prime := ⟨hp⟩
  have hcardF : Fintype.card K = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact hKcard
  let : CharP K p := charP_of_card_eq_prime_pow hcardF
  intro htwo
  have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp htwo
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with hp1 | hp2
  · exact hp.ne_one hp1
  · subst p
    exact (Nat.not_even_iff_odd.mpr hpOdd) even_two

end CFSG.GorensteinWalter
