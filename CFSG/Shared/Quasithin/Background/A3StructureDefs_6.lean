module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Adapters.StatedClassicalOrders
import CFSG.LieType.Ree.SuzukiOrder

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem card_of_isPSL {k p e : ℕ} (hk : 0 < k) (h : IsPSL k p e X) :
    Nat.card X = ((p ^ e) ^ (k * (k - 1) / 2) * ∏ i ∈ Finset.Icc 2 k, ((p ^ e) ^ i - 1)) /
      k.gcd (p ^ e - 1) :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl hk h

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.Stellmacher.CD.L3YC.L32
open CFSG.Quasithin
open CFSG.Blueprint
variable {X : Type} [Group X]

public theorem five_dvd_card_of_isSz {f : ℕ} (h : IsSz f X) :
    5 ∣ Nat.card X := by
  obtain ⟨-, a, -, K, _, _, hf, hK, ⟨e⟩⟩ := h
  rw [hf] at hK
  rw [Nat.card_congr e.toEquiv, CFSG.LieType.Ree.suzuki_order hK]
  have h2 : ((2 ^ (2 * a + 1)) ^ 2) % 5 = 4 := by
    rw [← pow_mul, show (2 * a + 1) * 2 = 4 * a + 2 by ring, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod]
    norm_num
  generalize 2 ^ (2 * a + 1) = q at h2 ⊢
  have h5 : 5 ∣ q ^ 2 + 1 := by omega
  exact Dvd.dvd.mul_left h5 _

end CFSG.Quasithin.Stellmacher.CD.L3YC.L32

namespace CFSG.Quasithin.SBd17
open CFSG.Blueprint
variable {X : Type} [Group X]

public theorem false_of_isSz {f : ℕ} (h : IsSz f X)
    (hc : Nat.card X = 20160) : False := by
  obtain ⟨-, a, ha, K, _, _, hf, hK, ⟨e⟩⟩ := h
  rw [hf] at hK
  rw [Nat.card_congr e.toEquiv, CFSG.LieType.Ree.suzuki_order hK] at hc
  rcases Nat.lt_or_ge a 2 with hlt | hge
  · obtain rfl : a = 1 := by omega
    norm_num at hc
  · have h5 : 2 ^ 5 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (2 * a + 1) = q at h5 hc
    have hq : 32 ≤ q := by simpa using h5
    have h1 : 32 * 32 ≤ q ^ 2 := by nlinarith
    have h2 : 31 ≤ q - 1 := by omega
    have h3 : 1025 ≤ q ^ 2 + 1 := by omega
    have h4 : 1024 * 31 * 1025 ≤ q ^ 2 * (q - 1) * (q ^ 2 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    omega

end CFSG.Quasithin.SBd17
