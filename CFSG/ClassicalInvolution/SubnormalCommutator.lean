module

public import CFSG.ClassicalInvolution.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.ClassicalInvolution

open CFSG.Open
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutator_zpowers_le_of_isSubnormal [Finite G] {H K U : Subgroup G} (hHK : IsSubnormal H K)
    (hUK : U ≤ K) (hKU : K ≤ Subgroup.normalizer (U : Set G)) (hU : IsPGroup 2 U) {g : G}
    (hgH : g ∈ H) (hg : Odd (orderOf g)) :
    ⁅U, Subgroup.zpowers g⁆ ≤ H ⊓ U := by
  induction hHK generalizing g with
  | refl H =>
    rw [Subgroup.commutator_le]
    intro u hu h hh
    have hhK : h ∈ H := (Subgroup.zpowers_le.mpr hgH) hh
    refine ⟨?_, commutator_mem_of_left hu (hKU hhK)⟩
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hUK hu) hhK) (H.inv_mem (hUK hu))) (H.inv_mem hhK)
  | @step H M K hHM hHMn hMK ih =>
    have hgM : g ∈ M := hHM hgH
    have hMK' : M ≤ K := IsSubnormal.le hMK
    have hzK : Subgroup.zpowers g ≤ Subgroup.normalizer (U : Set G) :=
      (Subgroup.zpowers_le.mpr (hKU (hMK' hgM)))
    have hcop : Nat.Coprime (Nat.card (Subgroup.zpowers g)) (Nat.card U) := by
      obtain ⟨k, hk⟩ := hU.exists_card_eq
      rw [Nat.card_zpowers, hk]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hg)
    have hIH : ⁅U, Subgroup.zpowers g⁆ ≤ M ⊓ U := ih hUK hKU hgM hg
    refine (LocalAnalysis.RankThreeUC.Section5.CharacteristicPrimeCoreDetectingAction.comm_le_comm_comm U (Subgroup.zpowers g) hzK
      hcop).trans ((Subgroup.commutator_mono hIH le_rfl).trans ?_)
    rw [Subgroup.commutator_le]
    intro w hw h hh
    have hhH : h ∈ H := (Subgroup.zpowers_le.mpr hgH) hh
    refine ⟨?_, commutator_mem_of_left hw.2 (hKU (hMK' (hHM hhH)))⟩
    have hconj : w * h * w⁻¹ ∈ H := by
      have hn := hHMn.conj_mem ⟨h, hHM hhH⟩ (by simpa [Subgroup.mem_subgroupOf] using hhH)
        ⟨w, hw.1⟩
      simpa [Subgroup.mem_subgroupOf] using hn
    rw [commutatorElement_def]
    exact H.mul_mem hconj (H.inv_mem hhH)

end CFSG.ClassicalInvolution

end

namespace CFSG.ComponentClassification.HarrisLit.T1.F3L225
open CFSG
open Subgroup
open scoped commutatorElement MatrixGroups
variable {Q : Type} [Group Q] [Finite Q]

public theorem commutator_zpowers_le_of_isSubnormal {A M U : Subgroup Q} (hMA : M ≤ A)
    (hMs : (M.subgroupOf A).IsSubnormal) (hUA : U ≤ A) (hAU : A ≤ normalizer (U : Set Q))
    (hU : IsPGroup 2 U) {g : Q} (hgM : g ∈ M) (hg : Odd (orderOf g)) :
    ⁅U, zpowers g⁆ ≤ M ⊓ U := by
  have hgA : g ∈ A := hMA hgM
  have hzA : zpowers g ≤ A := zpowers_le.mpr hgA
  have hzU : zpowers g ≤ normalizer (U : Set Q) := hzA.trans hAU
  have hcop : Nat.Coprime (Nat.card (zpowers g)) (Nat.card U) := by
    obtain ⟨k, hk⟩ := hU.exists_card_eq
    rw [Nat.card_zpowers, hk]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hg)
  suffices key : ∀ H : Subgroup ↥A, H.IsSubnormal → M.subgroupOf A ≤ H →
      ⁅U, zpowers g⁆ ≤ H.map A.subtype ⊓ U by
    have h1 := key _ hMs le_rfl
    rwa [subgroupOf_map_subtype, inf_eq_left.mpr hMA] at h1
  intro H hH
  induction hH with
  | top =>
    intro _
    rw [← MonoidHom.range_eq_map, range_subtype]
    refine le_inf ?_ ?_
    · rw [Subgroup.commutator_le]
      intro u hu h hh
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (hUA hu) (hzA hh)) (inv_mem (hUA hu))) (inv_mem (hzA hh))
    · rw [Subgroup.commutator_le]
      intro u hu h hh
      exact commutator_mem_of_left hu (hzU hh)
  | step H H' hle hH' hN ih =>
    intro hMH
    have hIH := ih (hMH.trans hle)
    refine (LocalAnalysis.RankThreeUC.Section5.CharacteristicPrimeCoreDetectingAction.comm_le_comm_comm U (zpowers g)
      hzU hcop).trans ((Subgroup.commutator_mono hIH le_rfl).trans ?_)
    rw [Subgroup.commutator_le]
    intro w hw h hh
    obtain ⟨hwH', hwU⟩ := mem_inf.mp hw
    obtain ⟨w', hw'H', rfl⟩ := hwH'
    have hhM : h ∈ M := (zpowers_le.mpr hgM) hh
    have hhA : h ∈ A := hMA hhM
    have hhH : (⟨h, hhA⟩ : ↥A) ∈ H := hMH hhM
    refine mem_inf.mpr ⟨?_, commutator_mem_of_left hwU
      (hzU hh)⟩
    have hconj := hN.conj_mem ⟨⟨h, hhA⟩, hle hhH⟩ hhH ⟨w', hw'H'⟩
    refine ⟨w' * ⟨h, hhA⟩ * w'⁻¹ * ⟨h, hhA⟩⁻¹, mul_mem hconj (inv_mem hhH), ?_⟩
    simp [commutatorElement_def]

end CFSG.ComponentClassification.HarrisLit.T1.F3L225
