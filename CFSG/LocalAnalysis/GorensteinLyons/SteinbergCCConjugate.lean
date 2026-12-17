module

public import CFSG.Foundations.Basic

public section

namespace CFSG.LocalAnalysis.GorensteinLyons

open Subgroup

variable {G : Type*} [Group G]

theorem inv_mul_mul_mem_conjugate {H : Subgroup G} {g h : G} (hh : h ∈ H) :
    g⁻¹ * h * g ∈ CFSG.conjugate H g := by
  rw [GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv, show g * (g⁻¹ * h * g) * g⁻¹ = h by group]
  exact hh

theorem mem_normalizer_iff_conjugate_eq {H : Subgroup G} {g : G} :
    g ∈ normalizer (H : Set G) ↔ CFSG.conjugate H g = H := by
  rw [mem_normalizer_iff]
  constructor
  · intro h
    ext x
    rw [GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv]
    exact (h x).symm
  · intro h x
    rw [← GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv, h]

end CFSG.LocalAnalysis.GorensteinLyons
