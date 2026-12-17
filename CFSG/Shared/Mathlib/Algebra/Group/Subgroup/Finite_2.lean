module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.Sporadic.Recognition.JankoWong.KleinOrder
variable {G : Type*} [Group G]

public theorem exists_fixed_lift {N : Subgroup G} [N.Normal] (hodd : Odd (Nat.card N)) {σ : G →* G}
    (hσ : ∀ g, σ (σ g) = g) (hN : N ≤ N.comap σ) {x : G ⧸ N}
    (hx : QuotientGroup.map N N σ hN x = x) : ∃ g : G, σ g = g ∧ (g : G ⧸ N) = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, hk⟩ := hodd
  have hg : g⁻¹ * σ g ∈ N := by
    rw [QuotientGroup.map_mk] at hx
    exact QuotientGroup.eq.mp hx.symm
  refine ⟨g * (g⁻¹ * σ g) ^ (k + 1), fixed_mul_pow hσ hk hg, ?_⟩
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (N.pow_mem hg _), mul_one]

end CFSG.Sporadic.Recognition.JankoWong.KleinOrder

namespace CFSG.Quasithin

public theorem szN10_isPGroup_sup {G : Type} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A ≤ Subgroup.normalizer (B : Set G)) (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) :
    IsPGroup 2 ↥(A ⊔ B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hA.exists_card_eq
  obtain ⟨b, hb⟩ := hB.exists_card_eq
  have hc := nfCard_sup_mul_card_inf hAB
  rw [ha, hb, ← pow_add] at hc
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hc)
  exact IsPGroup.of_card hk

end CFSG.Quasithin
