module

public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Order.CompletePartialOrder

namespace CFSG.GorensteinWalter
universe u v

public lemma center_eq_bot_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hZ : Subgroup.center H = ⊥) : Subgroup.center G = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  rw [Subgroup.mem_bot]
  have hx' : e x ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro y
    rcases (e.surjective y) with ⟨z, hz⟩
    rw [← hz]
    simpa [map_mul] using congrArg e ((Subgroup.mem_center_iff.mp hx) z)
  have hx'' : e x = 1 := Subgroup.mem_bot.mp (by rwa [hZ] at hx')
  calc
    x = e.symm (e x) := (e.symm_apply_apply x).symm
    _ = e.symm 1 := by rw [hx'']
    _ = 1 := map_one e.symm

end CFSG.GorensteinWalter

namespace CFSG

public theorem mem_center_map {A B : Type*} [Group A] [Group B] (e : A ≃* B) {x : A}
    (h : x ∈ Subgroup.center A) : e x ∈ Subgroup.center B := by
  rw [Subgroup.mem_center_iff] at h ⊢
  intro g
  rw [← e.apply_symm_apply g, ← map_mul, ← map_mul, h (e.symm g)]

end CFSG

namespace CFSG.GH74.GLS.LU.Local
open Subgroup

public theorem mem_center_equiv_iff {A B : Type*} [Group A] [Group B] (e : A ≃* B) {a : A} :
    e a ∈ center B ↔ a ∈ center A := by
  rw [← Subgroup.map_center_eq e]
  constructor
  · rintro ⟨c, hc, hce⟩
    have : c = a := e.injective hce
    rwa [← this]
  · intro h
    exact ⟨a, h, rfl⟩

end CFSG.GH74.GLS.LU.Local

namespace CFSG.RankThree.PartOne.KCOrthogonalDescent
variable {G : Type} [Group G]

public theorem map_center_equiv (φ : G ≃* G) : (Subgroup.center G).map φ.toMonoidHom = Subgroup.center G
    := by
  ext x
  rw [Subgroup.mem_map_equiv]
  constructor
  · intro hx
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    have := hx (φ.symm g)
    have h2 := congrArg φ this
    simpa using h2
  · intro hx
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    have := hx (φ g)
    apply φ.injective
    simpa using this

end CFSG.RankThree.PartOne.KCOrthogonalDescent
