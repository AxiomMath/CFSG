module

public import CFSG.GH74.GLS.Basic
public import CFSG.GroupTheory.PCore.SubgroupCore

public section

namespace CFSG.RankThree.PartTwo.Sec15.F153L3C2

open CFSG CFSG.GH74.GLS

variable {X : Type*} [Group X]

theorem coprime_card_pPrimeCoreOf [Finite X] (p : ℕ) (K : Subgroup X) :
    Nat.Coprime p (Nat.card (pPrimeCoreOf p K)) := by
  have e : Nat.card (pPrimeCoreOf p K) = Nat.card (pPrimeCore p ↥K) :=
    Subgroup.card_map_of_injective K.subtype_injective
  rw [e]
  exact LocalAnalysis.GLTheoremA.MI.pPrimeCore_coprime_card_any p ↥K

theorem le_pPrimeCoreOf_of_normalized [Finite X] {p : ℕ} {C W : Subgroup X} (hWC : W ≤ C)
    (hnorm : ∀ c ∈ C, ∀ w ∈ W, c * w * c⁻¹ ∈ W) (hcop : Nat.Coprime p (Nat.card W)) :
    W ≤ pPrimeCoreOf p C := by
  have hN : (W.subgroupOf C).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hnorm g g.2 n hn⟩
  have hcard : Nat.card (W.subgroupOf C) = Nat.card W :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWC).toEquiv
  have hle : W.subgroupOf C ≤ pPrimeCore p ↥C :=
    le_sSup ⟨hN, by rw [hcard]; exact hcop⟩
  intro w hw
  exact ⟨⟨w, hWC hw⟩, hle (Subgroup.mem_subgroupOf.mpr hw), rfl⟩

end CFSG.RankThree.PartTwo.Sec15.F153L3C2
