module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace CFSG.RankThree.PartOne.S15K

public theorem exists_isPrimitiveRoot_of_dvd {K : Type*} [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ Nat.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card Kˣ := by rwa [Nat.card_units]
  obtain ⟨ζ₀, hζ₀⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine ⟨(ζ₀ : K), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, ← hζ₀]
  exact IsPrimitiveRoot.orderOf ζ₀

end CFSG.RankThree.PartOne.S15K
