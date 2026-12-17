module

public import CFSG.LocalAnalysis.ComponentClassification.SmallLocalFitting
public import CFSG.LocalAnalysis.EvenSporadicStandard.SolomonRed.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.GroupTheory.LocalCores.Layer

public section

namespace CFSG.EvenSporadicStandard.SolomonRed

open Subgroup CFSG CFSG.LocalCores

variable {K : Type*} [Group K] [Finite K]

theorem component_isSimple (hF : fittingSubgroup K = ⊥) {L : Subgroup K} (hL : IsComponent L) :
    IsSimpleGroup ↥L := by
  have hc := TwoHS.GH312.center_component_eq_bot' hF hL
  have := hL.1.2.1
  let e : ↥L ⧸ Subgroup.center ↥L ≃* ↥L :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  exact e.symm.isSimpleGroup

theorem component_nonab (hF : fittingSubgroup K = ⊥) {L : Subgroup K} (hL : IsComponent L) :
    ∃ a ∈ L, ∃ b ∈ L, a * b ≠ b * a := by
  have hc := TwoHS.GH312.center_component_eq_bot' hF hL
  let e : ↥L ⧸ Subgroup.center ↥L ≃* ↥L :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  obtain ⟨a, b, hab⟩ := hL.1.2.2
  refine ⟨(e a : K), (e a).2, (e b : K), (e b).2, fun h => hab (e.injective ?_)⟩
  rw [map_mul, map_mul]
  exact Subtype.ext h

theorem component_inf_eq_bot (hF : fittingSubgroup K = ⊥) {L₁ L₂ : Subgroup K}
    (h₁ : IsComponent L₁) (h₂ : IsComponent L₂) (hne : L₁ ≠ L₂) : L₁ ⊓ L₂ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hc := ClassicalInvolution.Balance.LocalBalance.commute_of_isComponent_of_ne h₁ h₂ hne
  rw [mem_bot]
  exact eq_one_of_commute_of_simple (component_isSimple hF h₁) (component_nonab hF h₁) hx.1
    fun b hb => hc b hb x hx.2

theorem centralizer_layer_eq_bot (hF : fittingSubgroup K = ⊥) :
    centralizer (layer K : Set K) = ⊥ := by
  have hEc : (layer K).Characteristic := layer_characteristic
  have hEn : (layer K).Normal := inferInstance
  set C : Subgroup K := centralizer (layer K : Set K) with hC
  have hCn : C.Normal := Subgroup.normal_centralizer
  by_contra hCne
  obtain ⟨N, ⟨hNn, hNne, hNC⟩, hNmin⟩ :=
    (Set.toFinite {M : Subgroup K | M.Normal ∧ M ≠ ⊥ ∧ M ≤ C}).exists_minimal
      ⟨C, hCn, hCne, le_rfl⟩
  have hmin : ∀ M : Subgroup K, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
    intro M hM hMN
    by_cases hM1 : M = ⊥
    · exact Or.inl hM1
    · exact Or.inr (le_antisymm hMN (hNmin ⟨hM, hM1, hMN.trans hNC⟩ hMN))
  have hNF := le_generalizedFitting_of_minimal hNn hNne hmin
  have hgf : generalizedFitting K = layer K := by rw [generalizedFitting, hF, bot_sup_eq]
  rw [hgf] at hNF
  have hcomm : IsMulCommutative ↥N :=
    ⟨⟨fun x y => Subtype.ext ((mem_centralizer_iff.1 (hNC x.2) y (hNF y.2)).symm)⟩⟩
  have hle : N ≤ fittingSubgroup K := (fitting_characteristic (G := K)).2.2 N hNn inferInstance
  rw [hF] at hle
  exact hNne (le_bot_iff.1 hle)

theorem exists_component (hF : fittingSubgroup K = ⊥) (hK : ∃ x : K, x ≠ 1) :
    ∃ L : Subgroup K, IsComponent L := by
  by_contra hcon
  push Not at hcon
  have hE : layer K = ⊥ := layer_eq_bot_of_forall hcon
  have h := centralizer_layer_eq_bot hF
  rw [hE] at h
  obtain ⟨x, hx⟩ := hK
  apply hx
  have hx' : x ∈ centralizer ((⊥ : Subgroup K) : Set K) := by
    rw [mem_centralizer_iff]
    intro y hy
    have : y = 1 := hy
    rw [this]; simp
  rw [h] at hx'
  exact mem_bot.1 hx'

@[expose] def Rest (K : Type*) [Group K] (L₁ L₂ : Subgroup K) : Subgroup K :=
  sSup {L : Subgroup K | IsComponent L ∧ L ≠ L₁ ∧ L ≠ L₂}

theorem rest_le_centralizer {L₁ L₂ : Subgroup K} (h₁ : IsComponent L₁) (h₂ : IsComponent L₂) :
    Rest K L₁ L₂ ≤ centralizer ((L₁ ⊔ L₂ : Subgroup K) : Set K) := by
  refine sSup_le fun L ⟨hL, hL1, hL2⟩ => ?_
  rw [Subgroup.le_centralizer_iff]
  refine sup_le ?_ ?_
  · rw [← Subgroup.le_centralizer_iff]
    intro a ha
    rw [mem_centralizer_iff]
    intro b hb
    exact (ClassicalInvolution.Balance.LocalBalance.commute_of_isComponent_of_ne hL h₁ hL1 a ha b hb).symm
  · rw [← Subgroup.le_centralizer_iff]
    intro a ha
    rw [mem_centralizer_iff]
    intro b hb
    exact (ClassicalInvolution.Balance.LocalBalance.commute_of_isComponent_of_ne hL h₂ hL2 a ha b hb).symm

omit [Finite K] in
theorem rest_perfect (L₁ L₂ : Subgroup K) : ⁅Rest K L₁ L₂, Rest K L₁ L₂⁆ = Rest K L₁ L₂ := by
  refine le_antisymm (commutator_le_self _) (sSup_le fun L ⟨hL, _, _⟩ => ?_)
  calc L = ⁅L, L⁆ := (isPerfect_iff.mp hL.1.1).symm
    _ ≤ ⁅Rest K L₁ L₂, Rest K L₁ L₂⁆ :=
      commutator_mono (le_sSup ⟨hL, ‹_›, ‹_›⟩) (le_sSup ⟨hL, ‹_›, ‹_›⟩)

omit [Finite K] in
theorem layer_eq_sup_rest {L₁ L₂ : Subgroup K} (h₁ : IsComponent L₁) (h₂ : IsComponent L₂) :
    layer K = (L₁ ⊔ L₂) ⊔ Rest K L₁ L₂ := by
  apply le_antisymm
  · refine sSup_le fun L hL => ?_
    by_cases hL1 : L = L₁
    · exact hL1 ▸ le_sup_of_le_left le_sup_left
    by_cases hL2 : L = L₂
    · exact hL2 ▸ le_sup_of_le_left le_sup_right
    exact le_sup_of_le_right (le_sSup ⟨hL, hL1, hL2⟩)
  · refine sup_le (sup_le (component_le_layer h₁) (component_le_layer h₂)) (sSup_le ?_)
    rintro L ⟨hL, -, -⟩
    exact component_le_layer hL

section Involution

variable {z : K}

omit [Finite K] in
theorem rest_conj (hz : z * z = 1) {L₁ L₂ : Subgroup K}
    (hL₂ : L₂ = L₁.map (MulAut.conj z).toMonoidHom) :
    ∀ x ∈ Rest K L₁ L₂, z * x * z⁻¹ ∈ Rest K L₁ L₂ := by
  have hle : Rest K L₁ L₂ ≤ (Rest K L₁ L₂).comap (MulAut.conj z).toMonoidHom := by
    refine sSup_le fun L ⟨hL, hL1, hL2⟩ => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_sSup ⟨CGT.PushingUpLit.CGT6.isComponent_map_conj hL z, ?_, ?_⟩
    · intro h
      apply hL2
      calc L = (L.map (MulAut.conj z).toMonoidHom).map (MulAut.conj z).toMonoidHom :=
            (map_conj_map_conj_of_mul_self hz L).symm
        _ = L₁.map (MulAut.conj z).toMonoidHom := by rw [h]
        _ = L₂ := hL₂.symm
    · intro h
      apply hL1
      exact Subgroup.map_injective (MulAut.conj z).injective (h.trans hL₂)
  intro x hx
  exact hle hx

end Involution

end CFSG.EvenSporadicStandard.SolomonRed
