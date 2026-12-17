module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Balance.Group
public import CFSG.GroupTheory.PCore.CommutingBalance
public import CFSG.LocalAnalysis.EvenSporadicStandard.Common.Centralizer
public import CFSG.LocalAnalysis.EvenSporadicStandard.McLStd.Input
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.EvenSporadicStandard.Induction.Balance

open Subgroup CFSG CFSG.EvenSporadicStandard CFSG.EvenSporadicStandard.McLStd

theorem pPrimeCore_eq_bot_of_isSubnormal {G : Type} [Group G] [Finite G] {K H : Subgroup G}
    (hKH : K ≤ H) (hsub : (K.subgroupOf H).IsSubnormal) (hH : CFSG.pPrimeCore 2 ↥H = ⊥) :
    CFSG.pPrimeCore 2 ↥K = ⊥ := by
  have h1 := CFSG.Walter.map_pPrimeCore_le_of_isSubnormal hsub
  rw [hH, le_bot_iff] at h1
  have h2 := CFSG.pPrimeCore_map_subgroupOf 2 K H hKH
  rw [h1, Subgroup.map_bot] at h2
  exact (Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective).1 h2.symm

theorem isQuasisimple_of_pPrimeCore_eq_bot {G : Type} [Group G] {K : Subgroup G}
    (hq : CFSG.IsQuasisimple (↥K ⧸ CFSG.oddCore ↥K)) (hO : CFSG.pPrimeCore 2 ↥K = ⊥) :
    CFSG.IsQuasisimple ↥K := by
  have hO' : CFSG.oddCore ↥K = ⊥ := by
    rw [ComponentClassification.BMCase.gmat_oddCore_eq_pPrimeCore_two]
    exact hO
  let e : ↥K ⧸ CFSG.oddCore ↥K ≃* ↥K :=
    (QuotientGroup.quotientMulEquivOfEq hO').trans QuotientGroup.quotientBot
  exact CFSG.LocalCores.isQuasisimple_of_mulEquiv e hq

variable {G : Type} [Group G] {L : Subgroup G}

theorem normal_subgroupOf_inf_centralizer [Finite G] (h : StdHyp G L) {t u : G}
    (ht : t ∈ centralizer (L : Set G)) (ht2 : orderOf t = 2) {K : Subgroup G}
    (hK : K ≤ centralizer ({u} : Set G)) :
    ((centralizer ({u} : Set G) ⊓ L).subgroupOf (K ⊓ centralizer ({t} : Set G))).Normal := by
  refine ⟨fun b hb g => ?_⟩
  have hb' : (b : G) ∈ centralizer ({u} : Set G) ⊓ L := hb
  have hgK : (g : G) ∈ K := g.2.1
  have hgt : (g : G) ∈ centralizer ({t} : Set G) := g.2.2
  have hgL : (g : G) ∈ normalizer (L : Set G) := h.centralizer_le_normalizer ht ht2 hgt
  have hgu : (g : G) ∈ centralizer ({u} : Set G) := hK hgK
  show (g : G) * (b : G) * (g : G)⁻¹ ∈ centralizer ({u} : Set G) ⊓ L
  refine ⟨?_, (mem_normalizer_iff.1 hgL (b : G)).1 hb'.2⟩
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hgu hb'.1) (Subgroup.inv_mem _ hgu)

theorem eq_one_or_eq_of_center_card_two {B : Subgroup G} {u z : G} (hB : Nat.card (center ↥B) = 2)
    (huB : u ∈ B) (hu1 : u ≠ 1) (hucomm : ∀ b ∈ B, u * b = b * u) (hzB : z ∈ B)
    (hz : ∀ b ∈ B, z * b = b * z) : z = 1 ∨ z = u := by
  have hu : (⟨u, huB⟩ : ↥B) ∈ center ↥B := by
    rw [Subgroup.mem_center_iff]
    intro b
    exact Subtype.ext (hucomm b b.2).symm
  have hz' : (⟨z, hzB⟩ : ↥B) ∈ center ↥B := by
    rw [Subgroup.mem_center_iff]
    intro b
    exact Subtype.ext (hz b b.2).symm
  by_cases hz1 : z = 1
  · exact Or.inl hz1
  · refine Or.inr ?_
    have h1 : (⟨⟨z, hzB⟩, hz'⟩ : ↥(center ↥B)) ≠ 1 := fun h => hz1 (by
      have := congrArg (fun x : ↥(center ↥B) => ((x : ↥B) : G)) h
      simpa using this)
    have h2 : (⟨⟨u, huB⟩, hu⟩ : ↥(center ↥B)) ≠ 1 := fun h => hu1 (by
      have := congrArg (fun x : ↥(center ↥B) => ((x : ↥B) : G)) h
      simpa using this)
    have := congrArg (fun x : ↥(center ↥B) => ((x : ↥B) : G)) (eq_of_ne_one_of_card_two hB h1 h2)
    simpa using this

end CFSG.EvenSporadicStandard.Induction.Balance
