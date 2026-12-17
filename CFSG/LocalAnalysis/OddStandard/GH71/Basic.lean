module

public import CFSG.GH74.GLS.Balance.Step3Basic
public import CFSG.GH74.GLS.TwoThin.Basic
public import CFSG.Goldschmidt.Steps.G310Basic
public import CFSG.Adapters.ProjectiveSpecialLinear

public section

namespace CFSG.OddStandard.GH71

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS

variable {G : Type} [Group G]

theorem le_pPrimeCoreOf_of_odd {H W : Subgroup G} (hWH : W ≤ H) (hodd : Odd (Nat.card W))
    (hn : H ≤ normalizer (W : Set G)) : W ≤ pPrimeCoreOf 2 H := by
  have hnorm : (W.subgroupOf H).Normal := by
    refine ⟨fun n hn' g => ?_⟩
    have h1 : (g : G) * (n : G) * (g : G)⁻¹ ∈ W :=
      (mem_normalizer_iff.mp (hn g.2) n).mp hn'
    exact h1
  have hcard : Nat.card (W.subgroupOf H) = Nat.card W :=
    Nat.card_congr (subgroupOfEquivOfLe hWH).toEquiv
  have hle := ComponentClassification.UnbalancedGS.le_pPrimeCore_two_of_normal_odd hnorm (hcard ▸ hodd)
  intro w hw
  exact ⟨⟨w, hWH hw⟩, hle (show (⟨w, hWH hw⟩ : ↥H) ∈ W.subgroupOf H from hw), rfl⟩

theorem odd_card_of_le [Finite G] {A B : Subgroup G} (hAB : A ≤ B) (hB : Odd (Nat.card B)) :
    Odd (Nat.card A) :=
  Odd.of_dvd_nat hB (card_dvd_of_le hAB)

theorem pPrimeCoreOf_inf_le [Finite G] {H K : Subgroup G} (hKH : K ≤ H) :
    pPrimeCoreOf 2 H ⊓ K ≤ pPrimeCoreOf 2 K := by
  refine le_pPrimeCoreOf_of_odd inf_le_right
    (odd_card_of_le inf_le_left (Stage2.Signalizer.L52Two.odd_card_O H)) ?_
  intro k hk
  exact inf_normalizer_le_normalizer_inf ⟨Generic.BProg.B2.SD.TwoA7Geo.le_normalizer_pPrimeCoreOf' H (hKH hk), le_normalizer hk⟩

theorem exists_conj_sylow [Finite G] {p : ℕ} (hp : p.Prime) {Y P P' : Subgroup G}
    (hP : Open.fusionIsSylowIn p P Y) (hP' : Open.fusionIsSylowIn p P' Y) :
    ∃ c ∈ Y, P' = P.map (MulAut.conj c).toMonoidHom := by
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (Nat.card Y + 1)
  have hrY : ¬ r ∣ Nat.card Y := fun h =>
    absurd (Nat.le_of_dvd Nat.card_pos h) (by omega)
  have h2 : IsPGroup r ↥(⊥ : Subgroup G) := IsPGroup.of_bot
  obtain ⟨c, hc, hEq⟩ := Goldschmidt.G310.exists_conj_of_invariant_sylows hr hp h2
    hrY (by simp) hP hP' (by simp) (by simp)
  exact ⟨c, (mem_inf.mp hc).1, hEq⟩

theorem exists_conj_sylow_of_odd [Finite G] {p : ℕ} (hp : p.Prime) {N P P' : Subgroup G}
    (hN : Odd (Nat.card N)) (hP : Open.fusionIsSylowIn p P N) (hP' : Open.fusionIsSylowIn p P' N) :
    ∃ c ∈ N, P' = P.map (MulAut.conj c).toMonoidHom := by
  have h2 : IsPGroup 2 ↥(⊥ : Subgroup G) := IsPGroup.of_bot
  obtain ⟨c, hc, hEq⟩ := Goldschmidt.G310.exists_conj_of_invariant_sylows Nat.prime_two hp h2
    (Odd.not_two_dvd_nat hN) (by simp) hP hP' (by simp) (by simp)
  exact ⟨c, (mem_inf.mp hc).1, hEq⟩

end CFSG.OddStandard.GH71
