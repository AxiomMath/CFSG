module

public import CFSG.Quasithin.EmptyFaithful.S153LKsDef
import CFSG.Quasithin.EmptyFaithful.A38c4G2Center
import CFSG.Quasithin.EmptyFaithful.S153LKsA
import CFSG.Quasithin.Vol2.KGNatG2Order

namespace CFSG.Quasithin.S153M
open CFSG.QuasithinUnique
variable {L : Type} [Group L] [Finite L]

public theorem srt_false_g2 (hK : S153L.KsCover L) {K : Type}
    [Field K] [Finite K] {n : ℕ} (hn : 2 ≤ n) (hcard : Nat.card K = 2 ^ n)
    (e : ↥(CFSG.Open.quasithinG2 K) ≃* L) : False := by
  have hcp : CharP K 2 := CFSG.Quasithin.Vol2.KGNat.charP_two_of_card (by omega) hcard
  have h4 : 2 < Nat.card K := by
    rw [hcard]
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨c, hc0, hc1⟩ := CFSG.Quasithin.Vol2.KGNat.exists_ne_zero_ne_one (K := K) h4
  have hZ : Subgroup.center ↥(CFSG.Open.quasithinG2 K) = ⊥ := by
    rw [CFSG.QuasithinUnique.Bridge.Alt57Model.quasithinG2_eq_cayleyGroup]
    exact CFSG.Quasithin.A318Excl.center_cayleyGroup_eq_bot hc0 hc1
  have hZ1 : Nat.card (Subgroup.center L) = 1 := by
    rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv, hZ, Subgroup.card_bot]
  obtain ⟨N, hN, hcardL⟩ := hK.card_data_eq
  rw [hZ1, mul_one] at hcardL
  have h : S153L.KsOrd (Nat.card L) := by rw [hcardL]; exact hN
  rw [← Nat.card_congr e.toEquiv] at h
  have hc : Nat.card ↥(CFSG.Open.quasithinG2 K) =
      2 ^ (6 * n) * ((2 ^ (6 * n) - 1) * (2 ^ (2 * n) - 1)) := by
    rw [CFSG.QuasithinUnique.Bridge.Alt57Model.quasithinG2_eq_cayleyGroup,
      CFSG.Quasithin.Vol2.KGNat.card_cayleyGroup, hcard, ← pow_mul, ← pow_mul, mul_comm n 6,
      mul_comm n 2]
  rw [hc] at h
  exact S153L.ksOrd_ne_g2 hn h

end CFSG.Quasithin.S153M
