module

public import CFSG.LocalAnalysis.ABGTheoremB.TotallyInverted.Data
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.Walter.Transitivity.Coprime

namespace CFSG.ABGTheoremB.TotallyInverted.Sec10
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem exists_conjSub_eq_of_isSylowOf {p : ℕ} [Fact p.Prime] {A K X Y : Subgroup G}
    (hA : Nat.card A = 4) (hK : Odd (Nat.card K)) (hAK : A ≤ Subgroup.normalizer (K : Set G))
    (hX : IsSylowOf p X K) (hY : IsSylowOf p Y K) (hAX : A ≤ Subgroup.normalizer (X : Set G))
    (hAY : A ≤ Subgroup.normalizer (Y : Set G)) :
    ∃ c ∈ K ⊓ Subgroup.centralizer (A : Set G), conjSub c X = Y := by
  have hsolv : Group.IsSolvable K := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hK
  have hcop : Nat.Coprime (Nat.card A) (Nat.card K) := by
    rw [hA, show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_left.mpr hK).pow_left 2
  set π : Set Nat.Primes := {(⟨p, Fact.out⟩ : Nat.Primes)} with hπ
  have hpi : ∀ {Z : Subgroup G}, IsPGroup p Z → CFSG.IsPiSubgroup π Z := by
    intro Z hZ q hq
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hZ
    rw [hk] at hq
    have := (Nat.prime_dvd_prime_iff_eq q.2 Fact.out).mp (q.2.dvd_of_dvd_pow hq)
    rw [hπ]
    exact Set.mem_singleton_iff.mpr (Subtype.ext this)
  obtain ⟨S, hSK, hSπ, -, hXS, c, hc, hYS⟩ :=
    CFSG.Walter.Transitivity.exists_conjBy_of_coprime_action hAK hsolv hcop hX.le hY.le
      (hpi hX.isPGroup) (hpi hY.isPGroup) hAX hAY
  have hSp : IsPGroup p S := by
    rw [IsPGroup.iff_card]
    refine ⟨(Nat.card S).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd
      Nat.card_pos.ne' fun {d} hd hdS => ?_⟩
    have h := hSπ ⟨d, hd⟩ hdS
    rw [hπ] at h
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp h)
  have hSX : S = X := hX.eq_of_le hXS hSK hSp
  rw [hSX] at hYS
  refine ⟨c, hc, ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge hYS
  change Nat.card (conjSub c X) ≤ Nat.card Y
  rw [Conjugacy.card_conjSub, hX.card_eq, hY.card_eq]

end CFSG.ABGTheoremB.TotallyInverted.Sec10
