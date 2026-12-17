module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtE68SporComp
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.Quasithin.E6.Spor

open Subgroup CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.E6 CFSG.Quasithin.E6.Inn

@[expose] def NoCompAt (X : Type*) [Group X] (t : X) : Prop :=
  ∀ B : Subgroup (centralizer ({t} : Set X)), ¬ CFSG.IsComponent B

theorem NoCompAt.of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {t : X}
    (h : NoCompAt Y (e t)) : NoCompAt X t := by
  intro B hB
  let φ : centralizer ({t} : Set X) ≃* centralizer ({e t} : Set Y) :=
    ((centralizer ({t} : Set X)).equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr (map_centralizer_singleton_eq e t))
  exact h _ (isComponent_map_mulEquiv' φ hB)

theorem Cent2NoComp.of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : Cent2NoComp Y) : Cent2NoComp X := by
  intro D hD t htD ht2 hcomm
  refine NoCompAt.of_mulEquiv e (t := t) ?_
  refine h _ (H13.F431.U42.isSylowTwoOf_top_map' e hD) (e t) ⟨t, htD, rfl⟩
    (by rw [MulEquiv.orderOf_eq]; exact ht2) ?_
  rintro _ ⟨d, hd, rfl⟩
  change e d * e t = e t * e d
  rw [← map_mul, ← map_mul, hcomm d hd]

theorem cent2NoComp_of_centre {X : Type*} [Group X] [Finite X] {S : Subgroup X}
    (hS : IsSylowTwoOf S ⊤) {z₀ : X} (hz2 : orderOf z₀ = 2)
    (hZ : S ⊓ centralizer (S : Set X) = Subgroup.zpowers z₀) (hcomp : NoCompAt X z₀) :
    Cent2NoComp X := by
  intro D hD t htD ht2 hcomm
  obtain ⟨g, hg⟩ := H13.F431.U42.exists_conj_isSylowTwoOf_top hS hD
  have hDg : ∀ s ∈ S, g * s * g⁻¹ ∈ D := fun s hs => hg ▸ ⟨s, hs, rfl⟩
  obtain ⟨s₀, hs₀, hs₀t⟩ : ∃ s ∈ S, g * s * g⁻¹ = t := by
    rw [← hg] at htD
    obtain ⟨s, hs, hst⟩ := htD
    exact ⟨s, hs, hst⟩
  have hconj : g⁻¹ * t * g = s₀ := by rw [← hs₀t]; group
  have htS : g⁻¹ * t * g ∈ S := hconj ▸ hs₀
  have htc : g⁻¹ * t * g ∈ centralizer (S : Set X) := by
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    have h1 := hcomm _ (hDg s hs)
    calc s * (g⁻¹ * t * g) = g⁻¹ * ((g * s * g⁻¹) * t) * g := by group
      _ = g⁻¹ * (t * (g * s * g⁻¹)) * g := by rw [h1]
      _ = (g⁻¹ * t * g) * s := by group
  have hmem : g⁻¹ * t * g ∈ Subgroup.zpowers z₀ := hZ ▸ Subgroup.mem_inf.mpr ⟨htS, htc⟩
  have hord : orderOf (g⁻¹ * t * g) = 2 := by
    have := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) t
    rw [ht2] at this
    simpa using this
  have heq : g⁻¹ * t * g = z₀ := by
    rcases ProperTwoGeneratedCore.involution_zpowers_elements hz2 hmem with h | h
    · rw [h, orderOf_one] at hord
      omega
    · exact h
  refine NoCompAt.of_mulEquiv (MulAut.conj g⁻¹) (t := t) ?_
  have : (MulAut.conj g⁻¹) t = z₀ := by simpa using heq
  rw [this]
  exact hcomp

end CFSG.Quasithin.E6.Spor
