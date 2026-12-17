module

public import CFSG.Quasithin.Background.Equivariance
import CFSG.GroupTheory.ElementaryAbelianTransport

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

open Subgroup CFSG.Open CFSG.Quasithin

variable {G : Type} [Group G] [Finite G]

theorem thompsonJ_ne_bot_of_two_group {Y : Subgroup G} (hY : IsPGroup 2 Y) (h1 : Y ≠ ⊥) :
    thompsonJ Y ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A, hA⟩ := case1_exists_isMaxElemAbelian Y
  have h2 : 2 ∣ Nat.card Y := by
    obtain ⟨n, hn⟩ := hY.exists_card_eq
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact h1 (Subgroup.eq_bot_of_card_eq Y (by rw [hn, pow_zero]))
    rw [hn]
    exact dvd_pow_self 2 hn0
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := ↥Y) 2 h2
  have hZ : IsElemAbelian 2 (Subgroup.zpowers (t : G)) := by
    refine ⟨inferInstance, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have ht2 : (t : G) ^ 2 = 1 := by
      rw [← Subgroup.coe_pow, ← ht, pow_orderOf_eq_one, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht2, one_zpow]
  have hcard : Nat.card (Subgroup.zpowers (t : G)) = 2 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, ht]
  have hle : Subgroup.zpowers (t : G) ≤ Y := (Subgroup.zpowers_le).mpr t.2
  have h3 := hA.2.2 _ hle hZ
  intro hJ
  have hAbot : A = ⊥ := le_bot_iff.mp (hJ ▸ CGT.PushingUpLit.T2K.le_thompsonJ' hA)
  rw [hAbot, Subgroup.card_bot, hcard] at h3
  omega

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
