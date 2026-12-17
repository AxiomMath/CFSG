module

public import CFSG.LocalAnalysis.OddStandard.GH71.CoversTransfer
public import CFSG.GH74.GLS.Stage2.Bender.Thm2.L121Alt
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.OddStandard.GH71

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.Stage2.Local
  CFSG.GH74.GLS.Stage2.Bender.Thm2

variable {G : Type} [Group G] [Finite G]

theorem exists_mem_normalizer_of_conj_le {H R : Subgroup G} (hR : IsPGroup 2 ↥R) (hRH : R ≤ H)
    {h : G} (hle : R.map (MulAut.conj h).toMonoidHom ≤ pPrimeCoreOf 2 H ⊔ R) :
    ∃ n ∈ pPrimeCoreOf 2 H, n⁻¹ * h ∈ normalizer (R : Set G) := by
  set N := pPrimeCoreOf 2 H
  have hHN : H ≤ normalizer (N : Set G) := Generic.BProg.B2.SD.TwoA7Geo.le_normalizer_pPrimeCoreOf' H
  have hRN : R ≤ normalizer (N : Set G) := hRH.trans hHN
  have hNodd : Odd (Nat.card N) := Stage2.Signalizer.L52Two.odd_card_O H
  have hR'card : Nat.card (R.map (MulAut.conj h).toMonoidHom) = Nat.card R :=
    card_map_of_injective (MulAut.conj h).injective
  have hsylR : Open.fusionIsSylowIn 2 R (N ⊔ R) :=
    fusionIsSylowIn_two_of_sup hR hRN hNodd hR le_sup_right rfl
  have hsylR' : Open.fusionIsSylowIn 2 (R.map (MulAut.conj h).toMonoidHom) (N ⊔ R) :=
    fusionIsSylowIn_two_of_sup hR hRN hNodd (hR.map _) hle hR'card
  obtain ⟨c, hc, hcR⟩ := exists_conj_sylow Nat.prime_two hsylR hsylR'
  have hset := Subgroup.coe_mul_of_right_le_normalizer_left N R hRN
  have hc' : c ∈ ((N ⊔ R : Subgroup G) : Set G) := hc
  rw [hset] at hc'
  obtain ⟨n, hn, r₀, hr₀, rfl⟩ := hc'
  refine ⟨n, hn, ?_⟩
  rw [mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have h1 : h * y * h⁻¹ ∈ R.map (MulAut.conj h).toMonoidHom := ⟨y, hy, rfl⟩
    rw [hcR] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hwy
    have e : n⁻¹ * h * y * (n⁻¹ * h)⁻¹ = r₀ * w * r₀⁻¹ := by
      calc n⁻¹ * h * y * (n⁻¹ * h)⁻¹ = n⁻¹ * (h * y * h⁻¹) * n := by group
        _ = n⁻¹ * (n * r₀ * w * (n * r₀)⁻¹) * n := by rw [← hwy]
        _ = r₀ * w * r₀⁻¹ := by group
    rw [e]
    exact R.mul_mem (R.mul_mem hr₀ hw) (R.inv_mem hr₀)
  · intro hy
    have h1 : n * r₀ * (r₀⁻¹ * (n⁻¹ * h * y * (n⁻¹ * h)⁻¹) * r₀) * (n * r₀)⁻¹ ∈
        R.map (MulAut.conj (n * r₀)).toMonoidHom :=
      ⟨_, R.mul_mem (R.mul_mem (R.inv_mem hr₀) hy) hr₀, rfl⟩
    rw [← hcR] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hwy
    have e : y = w := by
      have e1 : h * w * h⁻¹ = h * y * h⁻¹ := by rw [hwy]; group
      exact (mul_left_cancel (mul_right_cancel e1)).symm
    rw [e]; exact hw

theorem centralizer_bar_le {H : Subgroup G} {z : G} (hzH : z ∈ H) (hz : orderOf z = 2) :
    centralizer ({QuotientGroup.mk' (pPrimeCore 2 ↥H) ⟨z, hzH⟩} : Set (HBar H)) ≤
      barIn H (centralizer ({z} : Set G)) := by
  intro x hx
  obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk'_surjective (pPrimeCore 2 ↥H) x
  set π := QuotientGroup.mk' (pPrimeCore 2 ↥H)
  have hcomm : π ⟨h, hh⟩ * π ⟨z, hzH⟩ = π ⟨z, hzH⟩ * π ⟨h, hh⟩ :=
    mem_centralizer_singleton_iff.mp hx
  have hz2 : IsPGroup 2 ↥(zpowers z) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
  have hzR : zpowers z ≤ H := zpowers_le.mpr hzH
  have hle : (zpowers z).map (MulAut.conj h).toMonoidHom ≤ pPrimeCoreOf 2 H ⊔ zpowers z := by
    rw [MonoidHom.map_zpowers, zpowers_le]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hmem : (⟨h, hh⟩ * ⟨z, hzH⟩ * ⟨h, hh⟩⁻¹ * ⟨z, hzH⟩⁻¹ : ↥H) ∈ pPrimeCore 2 ↥H := by
      rw [← QuotientGroup.eq_one_iff]
      show π (⟨h, hh⟩ * ⟨z, hzH⟩ * ⟨h, hh⟩⁻¹ * ⟨z, hzH⟩⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]; group
    have hO : h * z * h⁻¹ * z⁻¹ ∈ pPrimeCoreOf 2 H := ⟨_, hmem, rfl⟩
    have e : h * z * h⁻¹ = (h * z * h⁻¹ * z⁻¹) * z := by group
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left hO) (Subgroup.mem_sup_right (mem_zpowers z))
  obtain ⟨n, hn, hnc⟩ := exists_mem_normalizer_of_conj_le hz2 hzR hle
  rw [normalizer_zpowers_eq hz] at hnc
  have hnH : n ∈ H := L128.pPrimeCoreOf_le H hn
  refine ⟨⟨n⁻¹ * h, H.mul_mem (H.inv_mem hnH) hh⟩, hnc, ?_⟩
  obtain ⟨n', hn', rfl⟩ := hn
  show π (n'⁻¹ * ⟨h, hh⟩) = π ⟨h, hh⟩
  have h1 : π n' = 1 := (QuotientGroup.eq_one_iff _).mpr hn'
  rw [map_mul, map_inv, h1, inv_one, one_mul]

end CFSG.OddStandard.GH71
