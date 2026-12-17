module

public import CFSG.Open.LocalVocabulary
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

public section

namespace CFSG.Quasithin.H13.I1277

open CFSG.Open

theorem pcore_le_of_odd {G : Type} [Group G] [Finite G] {H P : Subgroup G} (hPH : P ≤ H)
    (hP2 : IsPGroup 2 ↥P) (hodd : ¬ 2 ∣ P.relIndex H) : pCoreOf 2 H ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP' : IsPGroup 2 ↥(P.subgroupOf H) :=
    hP2.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm
  have hidx : ¬ 2 ∣ (P.subgroupOf H).index := hodd
  have hN : IsPGroup 2 ↥(CFSG.pCore 2 ↥H) := CFSG.pCore_isPGroup
  have hNn : (CFSG.pCore 2 ↥H).Normal := CFSG.pCore_normal
  have hle : CFSG.pCore 2 ↥H ≤ (hP'.toSylow hidx : Subgroup ↥H) :=
    hN.le_sylow_of_normal (hP'.toSylow hidx)
  intro x hx
  unfold pCoreOf at hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  have hyP : y ∈ P.subgroupOf H := hle hy
  exact Subgroup.mem_subgroupOf.mp hyP

theorem mem_pcore_of_central {G : Type} [Group G] [Finite G] {H : Subgroup G} {z : G} (hzH : z ∈ H)
    (hzc : ∀ h ∈ H, h * z = z * h) (hz2 : z * z = 1) : z ∈ pCoreOf 2 H := by
  have hXH : Subgroup.zpowers z ≤ H := Subgroup.zpowers_le.mpr hzH
  have hXn : ∀ h ∈ H, ∀ x ∈ Subgroup.zpowers z, h * x * h⁻¹ ∈ Subgroup.zpowers z := by
    intro h hh x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hc : Commute h (z ^ k) := (show Commute h z from hzc h hh).zpow_right k
    rw [hc.eq, mul_inv_cancel_right]
    exact (Subgroup.zpowers z).zpow_mem (Subgroup.mem_zpowers z) k
  have h2 : z ^ 2 = 1 := by rw [pow_two]; exact hz2
  have hX2 : IsPGroup 2 ↥(Subgroup.zpowers z) := by
    have hdvd : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact IsPGroup.of_card (n := 0) (by simp [Nat.card_zpowers, h1])
    · exact IsPGroup.of_card (n := 1) (by simp [Nat.card_zpowers, h1])
  exact pcore_max H hXH hXn hX2 (Subgroup.mem_zpowers z)

end CFSG.Quasithin.H13.I1277

end
