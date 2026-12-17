module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3Trans
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec63PBase
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

variable {G : Type} [Group G]

theorem l34g_conjugate_conjugate_self (K : Subgroup G) {a : G} (ha : orderOf a = 2) :
    CFSG.conjugate (CFSG.conjugate K a) a = K := by
  rw [GF2Type.CenterFour.cj_conj_conj, mul_self_eq_one_of_orderOf_eq_two ha]
  ext g
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  simp

theorem l34g_isComponentIn_conjugate_centralizer {u : G} {I : Subgroup G}
    (h : IsComponentIn I (centralizer ({u} : Set G))) (g : G) :
    IsComponentIn (CFSG.conjugate I g) (centralizer ({g⁻¹ * u * g} : Set G)) := by
  have h' := h.map_mulEquiv (MulAut.conj g⁻¹)
  change IsComponentIn (CFSG.conjugate I g) (CFSG.conjugate (centralizer ({u} : Set G)) g) at h'
  rwa [conjugate_centralizer_singleton u g] at h'

theorem l34g_isComponentIn_conjugate_of_mem_normalizer {K H : Subgroup G}
    (h : IsComponentIn K H) {g : G} (hg : g ∈ normalizer (H : Set G)) :
    IsComponentIn (CFSG.conjugate K g) H := by
  have h' := h.map_mulEquiv (MulAut.conj g⁻¹)
  change IsComponentIn (CFSG.conjugate K g) (CFSG.conjugate H g) at h'
  rwa [sec63P_conjugate_eq_iff.mpr hg] at h'

end CFSG.OddStandard.SmallF3.Omega
