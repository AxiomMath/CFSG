module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.CharacterTheory.Burnside

namespace CFSG.SignalizerFunctorTheorem.NearModels

public theorem isSolvable_of_natCard {G : Type*} [Group G] [Finite G] {p q a b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (h : Nat.card G = p ^ a * q ^ b) : Group.IsSolvable G := by
  have := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq hpq
    (by rw [← Nat.card_eq_fintype_card, h])

end CFSG.SignalizerFunctorTheorem.NearModels

namespace CFSG.QuasithinUnique.Vol2Native.A312L

public theorem isSolvable_of_card_two_three {G : Type*} [Group G] [Finite G] {a b : ℕ}
    (h : Nat.card G = 2 ^ a * 3 ^ b) : Group.IsSolvable G := by
  let _ : Fintype G := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card]; exact h)

end CFSG.QuasithinUnique.Vol2Native.A312L

namespace CFSG.AGLEmbedding.ToralReduce

public theorem isSolvable_of_card_dvd_seventyTwo {X : Type*} [Group X] [Finite X]
    (h : Nat.card X ∣ 72) : Group.IsSolvable X := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := Nat.dvd_mul.1 (show Nat.card X ∣ 2 ^ 3 * 3 ^ 2 from h)
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hk₁
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hk₂
  have : Fintype X := Fintype.ofFinite X
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, ← hk])

end CFSG.AGLEmbedding.ToralReduce
