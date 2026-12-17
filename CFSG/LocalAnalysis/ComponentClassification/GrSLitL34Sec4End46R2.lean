module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34Sec4End46R
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34Sec5Rank
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Mathlib.Data.Finset.Sum

public section

namespace CFSG.ComponentClassification.GrSLit.GrS4

open CFSG Subgroup CFSG.ComponentClassification.UnbalancedLayer

variable {G : Type} [Group G]

theorem exists_eight_of_sq_mem [Finite G] (hSqC : L34SquareCenterFact) {J S : Subgroup G}
    (hJ : ⁅J, J⁆ = J) (hL : IsL34Type (J ⧸ Open.fusionZStar J)) (hS2 : IsPGroup 2 S)
    (hP : IsSylowTwoIn (S ⊓ J) J) {a₁ a₂ : G} (ha₁ : a₁ ∈ S ⊓ zStarIn J)
    (ha₂ : a₂ ∈ S ⊓ zStarIn J) (ha₁₁ : a₁ * a₁ = 1) (ha₂₂ : a₂ * a₂ = 1) (ha₁1 : a₁ ≠ 1)
    (ha₂1 : a₂ ≠ 1) (ha₁₂ : a₁ ≠ a₂) {u : G} (hu : u ∈ S ⊓ J) (huZ : u ∉ zStarIn J)
    (hu2 : u * u ∈ zStarIn J) :
    ∃ E : Subgroup G, E ≤ S ⊓ J ⊓ centralizer ({u} : Set G) ∧ IsElemTwo E ∧ Nat.card E = 2 ^ 3 := by
  have hZK : ∀ {z : G}, z ∈ zStarIn J → z ∈ coreActionKernel J := fun hz => by
    have h : zStarIn J = J ⊓ coreActionKernel J := GSThmB.map_fusionZStar_eq J
    rw [h] at hz
    exact (mem_inf.mp hz).2
  have hZJ : ∀ {z : G}, z ∈ zStarIn J → z ∈ J := fun hz => map_subtype_le _ hz
  have hcZ : ∀ z ∈ S ⊓ zStarIn J, ∀ p ∈ S ⊓ J, z * p = p * z := fun z hz p hp =>
    mul_comm_of_mem_coreActionKernel hS2 (mem_inf.mp hz).1 (hZK (mem_inf.mp hz).2)
      (mem_inf.mp hp).1 (mem_inf.mp hp).2
  have hZP : ∀ {z : G}, z ∈ S ⊓ zStarIn J → z ∈ S ⊓ J := fun hz =>
    mem_inf.mpr ⟨(mem_inf.mp hz).1, hZJ (mem_inf.mp hz).2⟩
  obtain ⟨z, hz, hzu⟩ := hSqC G J (S ⊓ J) hJ hL hP u hu hu2
  have hz' : z ∈ S ⊓ zStarIn J := mem_inf.mpr ⟨(mem_inf.mp (mem_inf.mp hz).1).1, (mem_inf.mp hz).2⟩
  have hzu' : z * u = u * z := hcZ z hz' u hu
  set y : G := u * z⁻¹ with hy
  have hyP : y ∈ S ⊓ J := mul_mem hu (inv_mem (hZP hz'))
  have hyy : y * y = 1 := by
    have hzi : z⁻¹ * u = u * z⁻¹ := by
      calc z⁻¹ * u = z⁻¹ * (u * z) * z⁻¹ := by group
        _ = z⁻¹ * (z * u) * z⁻¹ := by rw [hzu']
        _ = u * z⁻¹ := by group
    calc y * y = u * (z⁻¹ * u) * z⁻¹ := by rw [hy]; group
      _ = u * u * (z * z)⁻¹ := by rw [hzi]; group
      _ = 1 := by rw [hzu, mul_inv_cancel]
  have hyZ : y ∉ S ⊓ zStarIn J := fun h => huZ (by
    rw [show u = y * z by rw [hy]; group]
    exact mul_mem (mem_inf.mp h).2 (mem_inf.mp hz').2)
  have hyu : y * u = u * y := by
    rw [hy]
    calc u * z⁻¹ * u = u * (z⁻¹ * u) := by group
      _ = u * (u * z⁻¹) := by
        congr 1
        calc z⁻¹ * u = z⁻¹ * (u * z) * z⁻¹ := by group
          _ = z⁻¹ * (z * u) * z⁻¹ := by rw [hzu']
          _ = u * z⁻¹ := by group
  have hE₁ : IsElemTwo (zpowers a₁) := isElemTwo_zpowers ha₁₁
  have hc₁ : Nat.card ↥(zpowers a₁) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [pow_two]; exact ha₁₁) ha₁1
  have hZab : ∀ x ∈ S ⊓ zStarIn J, ∀ w ∈ S ⊓ zStarIn J, x * w = w * x := fun x hx w hw =>
    hcZ x hx w (hZP hw)
  have hE₂le : zpowers a₁ ⊔ zpowers a₂ ≤ S ⊓ zStarIn J :=
    sup_le (zpowers_le.mpr ha₁) (zpowers_le.mpr ha₂)
  obtain ⟨hE₂, hc₂⟩ := isElemTwo_sup_zpowers hE₁ ha₂₂ (fun h => by
    rcases eq_one_or_eq_of_mem_zpowers_of_mul_self ha₁₁ h with h1 | h1
    · exact ha₂1 h1
    · exact ha₁₂ h1.symm) (fun e he => hZab e (zpowers_le.mpr ha₁ he) a₂ ha₂)
  obtain ⟨hE₃, hc₃⟩ := isElemTwo_sup_zpowers hE₂ hyy (fun h => hyZ (hE₂le h))
    (fun e he => hcZ e (hE₂le he) y hyP)
  refine ⟨zpowers a₁ ⊔ zpowers a₂ ⊔ zpowers y, ?_, hE₃, by rw [hc₃, hc₂, hc₁]; norm_num⟩
  refine sup_le (fun e he => ?_) (zpowers_le.mpr ?_)
  · have heZ := hE₂le he
    exact mem_inf.mpr ⟨hZP heZ, mem_centralizer_singleton_iff.mpr (hcZ e heZ u hu)⟩
  · exact mem_inf.mpr ⟨hyP, mem_centralizer_singleton_iff.mpr hyu⟩

theorem exists_eight_le_of_l34 [Finite G] {J P : Subgroup G}
    (hL : IsL34Type (J ⧸ Open.fusionZStar J)) (hP : IsSylowTwoIn P J) :
    ∃ E : Subgroup G, E ≤ P ∧ IsElemTwo E ∧ 8 ≤ Nat.card E := by
  obtain ⟨F, hFJ, hF, hF8⟩ := exists_isElemTwo_of_three_le_pRank (GrS5.three_le_pRank_of_l34 hL)
  obtain ⟨h, -, hh⟩ := exists_conj_mem_of_isSylowTwoIn hP hFJ hF.isPGroup
  refine ⟨F.map (MulAut.conj h⁻¹).toMonoidHom, ?_, hF.map_conj h⁻¹, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    simpa [MulAut.conj_apply] using hh f hf
  · rw [card_map_of_injective (MulAut.conj h⁻¹).injective]
    exact hF8

end CFSG.ComponentClassification.GrSLit.GrS4
