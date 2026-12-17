module

public import CFSG.GH74.Generic.BProg.B3.S3Ctx29wDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.GH74.Generic.BProg.B3
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.Generic
open CFSG.GH74.Generic.BProg
open Subgroup
open scoped commutatorElement

public theorem Ctx29w.exists_E {G : Type} [Group G] [Finite G] {x y b : G} {K A B Q D J : Subgroup G}
    (h : Ctx29w G x K A B Q y b D J) :
    ∃ E : Subgroup G, E ≤ K ∧ A = E ⊔ zpowers x ∧ x ∉ E ∧ CFSG.IsElementaryAbelian 2 ↥E ∧
      Nat.card ↥E = 4 ∧ y ∈ E := by
  have hx : orderOf x = 2 := h.circ.1.1.1.1
  have hK : IsPCompIn 2 (centralizer ({x} : Set G)) K := h.circ.1.1.1.2.2
  have hZ := B1.PilotS3.center_trivial_of_shape3 hK h.shape.qShape3
  obtain ⟨E, hEK, hAE, hxE, hEel, hE4⟩ := S3Theta52.exists_E_of_src h.src hZ
  have hxK : x ∉ K := B1.PilotS5.not_mem_of_center_trivial hx hK.1 hZ
  refine ⟨E, hEK, hAE, hxE, hEel, hE4, ?_⟩
  obtain ⟨hyA, hyK⟩ := Subgroup.mem_inf.1 h.y_mem
  have hc : ∀ e ∈ E, ∀ k ∈ zpowers x, e * k = k * e := by
    intro e he k hk
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    exact (Commute.zpow_right (show Commute e x from
      Subgroup.mem_centralizer_singleton_iff.1 (hK.1 (hEK he))) n).eq
  rw [hAE] at hyA
  obtain ⟨e, he, k, hk, rfl⟩ := exists_mul_of_mem_sup_of_comm hc hyA
  have hkK : k ∈ K := by
    have := K.mul_mem (K.inv_mem (hEK he)) hyK
    simpa using this
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
  have hmod : x ^ (n % 2) = x ^ n := by
    have := zpow_mod_orderOf x n
    rwa [hx, Nat.cast_ofNat] at this
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · rw [← hmod, h0, zpow_zero, mul_one]
    exact he
  · exact absurd (by rw [← hmod, h1, zpow_one] at hkK; exact hkK) hxK

end CFSG.GH74.Generic.BProg.B3
