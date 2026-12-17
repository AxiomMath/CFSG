module

public import CFSG.GroupTheory.ElementaryAbelianTransport

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Open

theorem sec12J_card_inf_mul_relIndex {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card (K ⊓ H : Subgroup G) * H.relIndex K = Nat.card K := by
  have h1 : Nat.card (H.subgroupOf K) = Nat.card (K ⊓ H : Subgroup G) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [← h1]
  exact Subgroup.card_mul_index (H.subgroupOf K)

theorem sec12J_relIndex_le_two {Γ : Type*} [Group Γ] [Finite Γ] (E F : Subgroup Γ) [E.Normal]
    (hE : E.index = 2 ∨ E.index = 6) (hF : IsPGroup 2 F) : E.relIndex F ≤ 2 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hF
  have h1 : E.relIndex F ∣ 2 ^ n := hn ▸ Subgroup.relIndex_dvd_card E F
  have h2 : E.relIndex F ∣ E.index := Subgroup.relIndex_dvd_index_of_normal E F
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  by_contra hlt
  push Not at hlt
  have hk2 : 2 ≤ k := by
    by_contra hk'
    push Not at hk'
    interval_cases k <;> simp_all
  have h4 : 4 ∣ E.relIndex F := by
    rw [hk]
    exact (pow_dvd_pow 2 hk2 : 2 ^ 2 ∣ 2 ^ k)
  have h5 : 4 ∣ E.index := h4.trans h2
  rcases hE with h | h <;> rw [h] at h5 <;> omega

end CFSG.OddStandard.SmallF3.Omega
