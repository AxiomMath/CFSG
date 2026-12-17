module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5S888Lay
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Glue
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Statements2
public import CFSG.Blueprint.LieModelAPI
public import CFSG.GroupTheory.LocalCores.PrimeSetCore
import CFSG.Shared.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Orders

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

private theorem s888_oddCoreIn_eq_bot {G : Type} [Group G] [Finite G] {d : G} {I : Subgroup G}
    (h : IsOm6Z2 I) (hd : orderOf d = 2) (hcenter : centerIn I = zpowers d) :
    oddCoreIn I = ⊥ := by
  rw [← le_bot_iff]
  intro x hx
  have hxZ : x ∈ centerIn I := sec5o_oddCoreIn_le_centerIn h hx
  have hxd : x ∈ zpowers d := by rwa [hcenter] at hxZ
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxd
  have hd2 : d ^ 2 = 1 := by simpa [hd] using pow_orderOf_eq_one d
  have hx2 : x * x = 1 := by
    rw [← hk, ← zpow_add]
    have h2 : k + k = 2 * k := by ring
    rw [h2, zpow_mul]
    have hd2z : d ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]
      simpa [pow_two] using hd2
    rw [hd2z, one_zpow]
  have hdvd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [pow_two] using hx2)
  have hodd_x : Odd (orderOf x) := by
    have hx' := hx
    rw [oddCoreIn, CFSG.inSubgroup, Subgroup.mem_map] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have hdvd_y : orderOf y ∣ Nat.card (CFSG.oddCore ↥I) := Subgroup.orderOf_dvd_natCard _ hy
    have hodd_y : Odd (orderOf y) := (GH74.GLS.SP.Local.zstar_odd_card_oddCore (H := ↥I)).of_dvd_nat hdvd_y
    have hxy : orderOf x = orderOf y := by rw [← hyx]; exact Subgroup.orderOf_coe y
    rwa [hxy]
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
  · exact orderOf_eq_one_iff.mp h1
  · rw [h1] at hodd_x; exact absurd hodd_x (by decide)

theorem sec5_setting_data (h52a : Asc82Lemma52a) (h52b : Asc82Lemma52b) (h56 : Asc82Lemma56)
    (hZ : Asc82ZExists) (hB : Asc82Sec5FactB5) (h512b : Asc82Lemma512b) {G : Type} [Group G]
    [Finite G] {d : G} {I : Subgroup G} (hs : Sec5Setting G d I) :
    layerC5 d = I ∧ centerIn I = zpowers d ∧ oddCoreIn I = ⊥ ∧ IsTwoU43 ↥I ∧
      ∃ (S' : Subgroup G) (z' r' : G) (B' A' : Subgroup G), Sec5RCtx G d I S' z' r' B' A' := by
  have hlayer : layerC5 d = I := layerC5_eq_of_setting h52a hs
  obtain ⟨S', z', r', B', A', hR⟩ := sec5_exists_rctx h52b h56 hZ hB hs
  have hcenter : centerIn I = zpowers d := h512b G d I S' z' r' B' A' hR
  have hcore : oddCoreIn I = ⊥ := s888_oddCoreIn_eq_bot hs.isOm6Z2 hs.involution hcenter
  have hbot : CFSG.oddCore ↥I = ⊥ := by
    rw [oddCoreIn, CFSG.inSubgroup] at hcore
    exact (Subgroup.map_eq_bot_iff_of_injective (CFSG.oddCore ↥I)
      (Subgroup.subtype_injective I)).mp hcore
  have htwo : IsTwoU43 ↥I := by
    let e : (↥I ⧸ CFSG.oddCore ↥I) ≃* ↥I :=
      (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
    exact isTwoU43_of_mulEquiv e hs.twoU43
  exact ⟨hlayer, hcenter, hcore, htwo, S', z', r', B', A', hR⟩

end CFSG.OddStandard.SmallF3.Omega
