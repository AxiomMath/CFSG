module

public import CFSG.LocalAnalysis.SignalizerFunctor.TwoPrimeOrderSolvability

public section

namespace CFSG.LocalAnalysis.ComponentInitial

theorem isSolvable_of_card_primeFactors_le_two {G : Type*} [Group G] [Finite G]
    (h : (Nat.card G).primeFactors.card ≤ 2) : Group.IsSolvable G := by
  have hcard : Nat.card G ≠ 0 := Nat.card_pos.ne'
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ∀ r ∈ (Nat.card G).primeFactors, r = p ∨ r = q := by
    interval_cases hk : (Nat.card G).primeFactors.card
    · rw [Finset.card_eq_zero] at hk
      exact ⟨2, 2, Nat.prime_two, Nat.prime_two, fun r hr => by
        rw [hk] at hr
        simp at hr⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hk
      have hpa : a.Prime := Nat.prime_of_mem_primeFactors (ha ▸ Finset.mem_singleton_self a)
      refine ⟨a, a, hpa, hpa, fun r hr => ?_⟩
      rw [ha, Finset.mem_singleton] at hr
      exact Or.inl hr
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hk
      refine ⟨a, b, Nat.prime_of_mem_primeFactors (hab ▸ Finset.mem_insert_self a {b}),
        Nat.prime_of_mem_primeFactors
          (hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), fun r hr => ?_⟩
      rwa [hab, Finset.mem_insert, Finset.mem_singleton] at hr
  exact CFSG.SignalizerFunctor.Helpers.two_prime_order_solvable G p q hp hq
    fun r hr hdvd => hpq r (Nat.mem_primeFactors.mpr ⟨hr, hdvd, hcard⟩)

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.Quasithin.SzG11G94
variable {G : Type*} [Group G] [Finite G]

public theorem isSolvable_of_prime_divisors {p q : ℕ}
    (h : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r = p ∨ r = q) : Group.IsSolvable G := by
  classical
  refine CFSG.LocalAnalysis.ComponentInitial.isSolvable_of_card_primeFactors_le_two ?_
  have hsub : (Nat.card G).primeFactors ⊆ {p, q} := by
    intro r hr
    obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.1 hr
    simpa using h r hrp hrd
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end CFSG.Quasithin.SzG11G94

namespace CFSG.LocalAnalysis.GLTheoremA.TD42

public theorem _root_.CFSG.Quasithin.SzG11G94.isSolvable_of_card_dvd_two_pow_mul_three_pow {G : Type*} [Group G] [Finite G] {a b : ℕ}
    (h : Nat.card G ∣ 2 ^ a * 3 ^ b) : Group.IsSolvable G := by
  apply CFSG.LocalAnalysis.ComponentInitial.isSolvable_of_card_primeFactors_le_two
  have hsub : (Nat.card G).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hdvd, -⟩ := hp
    have h2 : p ∣ 2 ^ a * 3 ^ b := hdvd.trans h
    rcases (Nat.Prime.dvd_mul hpp).1 h2 with h3 | h3
    · have := hpp.dvd_of_dvd_pow h3
      rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 this]
      simp
    · have := hpp.dvd_of_dvd_pow h3
      rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).1 this]
      simp
  calc (Nat.card G).primeFactors.card ≤ ({2, 3} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 2 := by decide

end CFSG.LocalAnalysis.GLTheoremA.TD42
