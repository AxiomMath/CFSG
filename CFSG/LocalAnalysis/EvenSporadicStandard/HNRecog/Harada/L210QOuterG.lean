module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Harada.NMAR
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.LocalAnalysis.EvenSporadicStandard.HNRecog.Harada.Basic
import CFSG.Shared.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Harada

open Subgroup CFSG.EvenSporadicStandard.HNRecog.HaradaLA

variable {G : Type} [Group G] [Finite G] {t z z₁ : G} {ι : Elem2 6 →* G} {zv : V6}
  {R0 F : Subgroup G} (h : Setting25 G t z z₁ ι zv R0 F)

theorem mem_Cgrp_of_comm_mem_zpowers {v : G} (hv : v ∈ ι.range) (hvR : v ∉ Rgrp h) {x : G}
    (hx : x ∈ Rgrp h) (hc : x * v * x⁻¹ * v⁻¹ ∈ zpowers z) : x ∈ Cgrp ι zv := by
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp hv
  set a : V6 := Multiplicative.toAdd b with ha
  have hca : coordElt ι a = v := by
    rw [ha]
    simpa [coordElt] using hb
  have hba_ne : bil a zv ≠ 0 := by
    intro h0
    exact hvR (Cgrp_le_Rgrp h (mem_Cgrp.mpr ⟨a, h0, hca⟩))
  have hba : bil a zv = 1 := zmod_two_eq_one hba_ne
  obtain ⟨u, hx_eich⟩ := Rgrp_eichActs h hx
  have hxconj : x * v * x⁻¹ = coordElt ι (eichF zv u a) := by
    rw [← hca, hx_eich.2 a]
  have hv_inv : v⁻¹ = coordElt ι a := by
    have hvv : coordElt ι a * coordElt ι a = 1 := by
      rw [← coordElt_add, L27.v6_add_self a, coordElt_zero]
    rw [← hca]
    exact inv_eq_of_mul_eq_one_right hvv
  have heichF : eichF zv u a = a + u + (bil a u + qm u) • zv := by
    rw [eichF, hba, one_smul, mul_one]
  have hcomm_eq : x * v * x⁻¹ * v⁻¹ = coordElt ι (u + (bil a u + qm u) • zv) := by
    rw [hxconj, hv_inv, ← coordElt_add, heichF]
    congr 1
    rw [show (a + u + (bil a u + qm u) • zv) + a
          = (a + a) + (u + (bil a u + qm u) • zv) by abel,
      L27.v6_add_self a, zero_add]
  have hmain : coordElt ι (u + (bil a u + qm u) • zv) ∈ zpowers z := by
    rw [← hcomm_eq]
    exact hc
  have hzero_or : u + (bil a u + qm u) • zv = 0 ∨ u + (bil a u + qm u) • zv = zv := by
    rcases mem_zpowers_two h.z_sq h.z_ne_one hmain with h1 | h1
    · left
      apply coordElt_injective h.injective_ι
      rw [h1, coordElt_zero]
    · right
      apply coordElt_injective h.injective_ι
      rw [h1, h.coord_z]
  have hu : u = 0 ∨ u = zv := by
    rcases hzero_or with h0 | h1
    · rcases zmod2_cases (bil a u + qm u) with hc0 | hc1
      · left
        rw [hc0, zero_smul, add_zero] at h0
        exact h0
      · right
        rw [hc1, one_smul] at h0
        have h2 : u + zv + zv = 0 + zv := by rw [h0]
        rwa [add_assoc, L27.v6_add_self zv, add_zero, zero_add] at h2
    · rcases zmod2_cases (bil a u + qm u) with hc0 | hc1
      · right
        rw [hc0, zero_smul, add_zero] at h1
        exact h1
      · left
        rw [hc1, one_smul] at h1
        exact add_right_cancel (h1.trans (zero_add zv).symm)
  have heich_id : ∀ y : V6, eichF zv u y = y := by
    intro y
    rcases hu with hu0 | huzv
    · rw [hu0]; exact eichF_zero zv y
    · rw [huzv]
      have hadd := @eichF_add_w zv 0 h.hD2.qm_zv (bil_zero_left zv) y
      rw [zero_add, eichF_zero] at hadd
      exact hadd
  have hx_comm : ∀ g ∈ ι.range, x * g = g * x := by
    rintro g ⟨b', hb'⟩
    have hcb' : coordElt ι (Multiplicative.toAdd b') = g := by
      simpa [coordElt] using hb'
    have hstep := hx_eich.2 (Multiplicative.toAdd b')
    rw [heich_id (Multiplicative.toAdd b')] at hstep
    rw [hcb'] at hstep
    exact mul_inv_eq_iff_eq_mul.mp hstep
  have hxcent : x ∈ centralizer (ι.range : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact (hx_comm g hg).symm
  have hxr : x ∈ ι.range := h.centralizer_le hxcent
  rw [← Rgrp_inf_range h]
  exact ⟨hx, hxr⟩

end CFSG.EvenSporadicStandard.HNRecog.Harada
