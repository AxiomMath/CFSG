module

public import CFSG.LocalAnalysis.StandardType.GGQTwoTrivial

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

open scoped commutatorElement

private theorem ggQ2s08g1_inf_pcore_le {G : Type} [Group G] {p : ℕ} {Y X O : Subgroup G}
    (hXY : X ≤ Y) (hOn : Y ≤ Subgroup.normalizer (O : Set G))
    (hOcop : Nat.Coprime p (Nat.card O)) :
    X ⊓ O ≤ LargeEvenPPrimeCoreOf p X := by
  have hK : (X ⊓ O).subgroupOf X ≤ CFSG.pPrimeCore p ↥X := by
    apply le_sSup
    refine ⟨?_, ?_⟩
    · rw [Subgroup.normal_subgroupOf_iff inf_le_left]
      intro o m ho hm
      exact ⟨X.mul_mem (X.mul_mem hm ho.1) (X.inv_mem hm),
        (Subgroup.mem_normalizer_iff.mp (hOn (hXY hm)) o).mp ho.2⟩
    · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
      exact Nat.Coprime.of_dvd_right (Subgroup.card_dvd_of_le inf_le_right) hOcop
  have h2 := Subgroup.map_mono (f := X.subtype) hK
  rw [Subgroup.map_subgroupOf_eq_of_le inf_le_left] at h2
  rw [LargeEvenPPrimeCoreOf, LargeEvenPPrimeCore]
  exact h2

theorem ggQ2s08_cross_commutes {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H X X' Bs : Subgroup G} (hX : LargeEvenPComponent p H X) (hX' : LargeEvenPComponent p H X')
    (hne : X ≠ X') (hBp : ∀ b ∈ Bs, b ^ p = 1) (hBH : Bs ≤ H)
    (_hBX : Bs ≤ Subgroup.normalizer (X : Set G)) (hBX' : Bs ≤ Subgroup.normalizer (X' : Set G))
    {n : G} (hnX : n ∈ X) (hnN : n ∈ Subgroup.normalizer (Bs : Set G)) :
    (∀ z ∈ Bs, ⁅X, Subgroup.zpowers z⁆ ≤ LargeEvenPPrimeCoreOf p X → n * z * n⁻¹ = z) ∧
      ∀ b ∈ Bs, ⁅n, b⁆ ∈ Bs ∧ ⁅X', Subgroup.zpowers ⁅n, b⁆⁆ ≤ LargeEvenPPrimeCoreOf p X' := by
  classical
  constructor
  · intro z hzBs hz
    have hcommO : ⁅n, z⁆ ∈ LargeEvenPPrimeCoreOf p X :=
      (Subgroup.commutator_le.mp hz) n hnX z (Subgroup.mem_zpowers z)
    have hcommBs : ⁅n, z⁆ ∈ Bs := by
      rw [commutatorElement_def]
      exact Bs.mul_mem ((Subgroup.mem_normalizer_iff.mp hnN z).mp hzBs) (Bs.inv_mem hzBs)
    have hcommp : (⁅n, z⁆) ^ p = 1 := hBp _ hcommBs
    have hOcop : Nat.Coprime p (Nat.card (LargeEvenPPrimeCoreOf p X)) := by
      rw [LargeEvenPPrimeCoreOf, Subgroup.card_map_of_injective X.subtype_injective]
      exact CFSG.pPrimeCore_coprime_card
    have h1 : ⁅n, z⁆ = 1 :=
      GGDichotomy.eq_one_of_mem_of_coprime hOcop hcommO hcommp
    rw [commutatorElement_eq_one_iff_mul_comm] at h1
    rw [h1]
    group
  · intro b hb
    have hcomm : (⁅X, X'⁆ : Subgroup G) ≤ LargeEvenPPrimeCoreOf p H := by
      rw [ggQ2x_pcore_eq p H]
      exact GGDichotomy.commutator_le_primeCore_of_ne
        ((largeEvenPComponent_iff_lBalance p H X).1 hX).2
        ((largeEvenPComponent_iff_lBalance p H X').1 hX').2 hne
    have hXO : X' ⊓ LargeEvenPPrimeCoreOf p H ≤ LargeEvenPPrimeCoreOf p X' :=
      ggQ2s08g1_inf_pcore_le hX'.1
        (fun h hh => mem_normalizer_largeEvenPPrimeCoreOf (Subgroup.le_normalizer hh))
        (by
          rw [LargeEvenPPrimeCoreOf, Subgroup.card_map_of_injective H.subtype_injective]
          exact CFSG.pPrimeCore_coprime_card)
    exact ggQ2nA_commutator_le (Q := X) (X := X') (Y := H)
      (O := LargeEvenPPrimeCoreOf p H) hnX hnN hb hX.1 hBH
      (fun h hh => mem_normalizer_largeEvenPPrimeCoreOf (Subgroup.le_normalizer hh))
      hcomm hXO hBX'

end CFSG.StandardType

end
