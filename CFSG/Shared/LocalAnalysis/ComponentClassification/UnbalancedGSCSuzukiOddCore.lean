module

public import CFSG.Blueprint.Catalog
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedGSCSuzukiOddCore

namespace CFSG.StandardType

public theorem fniSz_false_of_suzuki_centralizer {S : Type} [Group S] [Finite S] {f : ℕ}
    (hS : CFSG.Blueprint.SuzukiModel S 2 f) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s : S}
    (hsp : s ^ p = 1) (hs1 : s ≠ 1) {T : Subgroup S} (hT : ⁅T, T⁆ = T) (hT1 : T ≠ ⊥)
    (hTs : ∀ t ∈ T, t * s = s * t) : False := by
  have : Nontrivial ↥T := (Subgroup.nontrivial_iff_ne_bot T).2 hT1
  have : Group.IsPerfect ↥T := Subgroup.isPerfect_iff.2 hT
  have hev : 2 ∣ Nat.card ↥T := by
    by_contra h2
    have hodd : Odd (Nat.card ↥T) := Nat.odd_iff.2 (by omega)
    have := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
    exact Group.IsPerfect.not_isSolvable ↥T inferInstance
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 hev
  obtain ⟨-, a, ha, K, _, _, hfa, hKcard, ⟨e⟩⟩ := hS
  have hK : Nat.card K = 2 ^ (2 * a + 1) := by rw [← hfa]; exact hKcard
  have ht2 : orderOf (t : S) = 2 := by rw [Subgroup.orderOf_coe]; exact ht
  have hyo : orderOf (e (t : S)) = 2 := by rw [MulEquiv.orderOf_eq]; exact ht2
  obtain ⟨S₂, hS₂⟩ :=
    CFSG.ComponentClassification.UnbalancedGS.SuzukiOddCore.suzuki_involution_centralizer_sylow
      hK (e (t : S)) hyo
  have hsS : e s ∈ (S₂ : Subgroup (CFSG.Blueprint.suzukiGroup a K)) := by
    rw [hS₂]
    refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    change e s * e ↑t = e ↑t * e s
    rw [← map_mul, ← map_mul, (hTs t t.2).symm]
  have hsord : orderOf (e s) = p :=
    orderOf_eq_prime (by rw [← map_pow, hsp, map_one])
      (fun h1 => hs1 (e.injective (h1.trans (map_one e).symm)))
  have hpS : IsPGroup 2 (S₂ : Subgroup (CFSG.Blueprint.suzukiGroup a K)) := S₂.isPGroup
  obtain ⟨k, hk⟩ := hpS ⟨e s, hsS⟩
  have hdvd : p ∣ 2 ^ k := by
    have h1 : orderOf (⟨e s, hsS⟩ : (S₂ : Subgroup (CFSG.Blueprint.suzukiGroup a K))) ∣ 2 ^ k :=
      orderOf_dvd_of_pow_eq_one hk
    rwa [Subgroup.orderOf_mk, hsord] at h1
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

end CFSG.StandardType
