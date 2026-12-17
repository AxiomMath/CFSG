module

public import CFSG.GH74.GLS.Stage2.Local.P27.P3L4
public import CFSG.GH74.GLS.Stage2.Local.P27.L4Transport

public section

namespace CFSG.GH74.GLS.Stage2.Local.P27

open Subgroup CFSG CFSG.ABGLocalTools CFSG.GH74

variable {G : Type} [Group G] [Finite G]

theorem isCentralInvolution_of_mem_center_sylow {S : Subgroup G} (hS : IsSylowOf 2 S ⊤) {v : G}
    (hv2 : orderOf v = 2) (hvS : v ∈ S) (hvc : ∀ s ∈ S, s * v = v * s) : IsCentralInvolution v := by
  obtain ⟨Q, hQ⟩ := LocalAnalysis.RankThreeUC.Section5.NotIsPrimePowTwoPowSubOne.exists_sylow_coe hS
  exact ⟨hv2, Q, hQ ▸ hvS, fun s hs => hvc s (hQ ▸ hs)⟩

theorem isSylowOf_inf_centralizer_of_index_two {S : Subgroup G} {u : G}
    (hS : IsSylowOf 2 S ⊤) (hu2 : orderOf u = 2)
    (hnc : ¬ IsCentralInvolution u)
    (hidx : (S ⊓ centralizer ({u} : Set G)).relIndex S = 2) :
    IsSylowOf 2 (S ⊓ centralizer ({u} : Set G)) (centralizer ({u} : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set X := centralizer ({u} : Set G) with hX
  have huX : u ∈ X := mem_centralizer_iff.2 (fun h hh => by rw [Set.mem_singleton_iff.1 hh])
  have huc : ∀ x ∈ X, x * u = u * x := fun x hx => (mem_centralizer_iff.1 hx u rfl).symm
  obtain ⟨T₀, hT₀⟩ := exists_isSylowOf 2 X
  have huT₀ : u ∈ T₀ := Generic.BProg.B2.SD.TwoA7Term.mem_of_isSylowOf_of_central hT₀ huX hu2 huc
  obtain ⟨c, -, hc⟩ := CFSG.ComponentClassification.GHarris.exists_conj_le_of_isSylowOf hS
    (le_top : T₀ ≤ ⊤) hT₀.isPGroup
  set v := c * u * c⁻¹ with hv
  have hvS : v ∈ S := hc u huT₀
  have hv2 : orderOf v = 2 := by
    have := MulEquiv.orderOf_eq (MulAut.conj c) u
    rwa [MulAut.conj_apply, hu2] at this
  have hT₀v : cj c T₀ ≤ S ⊓ centralizer ({v} : Set G) := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨hc q hq, mem_centralizer_iff.2 ?_⟩
    intro h hh
    rw [Set.mem_singleton_iff.1 hh]
    have hqX : q ∈ X := hT₀.le hq
    have hq' : q * u = u * q := huc q hqX
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hv]
    calc c * u * c⁻¹ * (c * q * c⁻¹) = c * (u * q) * c⁻¹ := by group
      _ = c * (q * u) * c⁻¹ := by rw [hq']
      _ = c * q * c⁻¹ * (c * u * c⁻¹) := by group
  have hvnc : ¬ ∀ s ∈ S, s * v = v * s := by
    intro h
    apply hnc
    have hvc : IsCentralInvolution v := isCentralInvolution_of_mem_center_sylow hS hv2 hvS h
    have hconj : IsConj v u := isConj_iff.2 ⟨c⁻¹, by rw [hv]; group⟩
    exact isCentralInvolution_of_isConj_P27 hvc hconj
  have hCv : (S ⊓ centralizer ({v} : Set G)).relIndex S ≠ 1 := by
    intro h1
    rw [Subgroup.relIndex_eq_one] at h1
    apply hvnc
    intro s hs
    exact (mem_centralizer_iff.1 (h1 hs).2 v rfl).symm
  have hCu : 2 * Nat.card ↥(S ⊓ X) = Nat.card ↥S := by
    have h := Subgroup.relIndex_mul_card (S ⊓ X) S
    rwa [hidx, inf_eq_left.2 inf_le_left] at h
  have hCv2 : 2 * Nat.card ↥(S ⊓ centralizer ({v} : Set G)) ≤ Nat.card ↥S := by
    have h := Subgroup.relIndex_mul_card (S ⊓ centralizer ({v} : Set G)) S
    rw [inf_eq_left.2 inf_le_left] at h
    have hpos : 0 < Nat.card ↥S := Nat.card_pos
    have hr0 : (S ⊓ centralizer ({v} : Set G)).relIndex S ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      omega
    have hr2 : 2 ≤ (S ⊓ centralizer ({v} : Set G)).relIndex S := by omega
    calc 2 * Nat.card ↥(S ⊓ centralizer ({v} : Set G))
        ≤ (S ⊓ centralizer ({v} : Set G)).relIndex S * Nat.card ↥(S ⊓ centralizer ({v} : Set G)) :=
          Nat.mul_le_mul_right _ hr2
      _ = Nat.card ↥S := h
  have h1 : Nat.card ↥T₀ ≤ Nat.card ↥(S ⊓ centralizer ({v} : Set G)) := by
    rw [← card_cj c T₀]
    exact Subgroup.card_le_of_le hT₀v
  have h2 : Nat.card ↥(S ⊓ X) ≤ Nat.card ↥T₀ := by
    obtain ⟨k, -, hk⟩ := CFSG.ComponentClassification.GHarris.exists_conj_le_of_isSylowOf hT₀
      (inf_le_right : S ⊓ X ≤ X) hS.isPGroup.to_inf_left
    have : cj k (S ⊓ X) ≤ T₀ := by
      rintro y ⟨a, ha, rfl⟩
      exact hk a ha
    rw [← card_cj k (S ⊓ X)]
    exact Subgroup.card_le_of_le this
  have h3 : Nat.card ↥(S ⊓ X) = Nat.card ↥T₀ := by omega
  exact isSylowOf_of_card inf_le_right (by rw [h3, hT₀.card_eq])

end CFSG.GH74.GLS.Stage2.Local.P27
