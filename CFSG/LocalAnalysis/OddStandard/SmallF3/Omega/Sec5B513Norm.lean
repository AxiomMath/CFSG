module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6FactDefs
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

variable {G : Type} [Group G]

theorem sec5b513_mem_normalizer_twoRes {H : Subgroup G} {g : G}
    (hg : g ∈ normalizer (H : Set G)) : g ∈ normalizer ((twoRes H : Subgroup G) : Set G) := by
  have h1 : g ∈ normalizer ({x : G | x ∈ H ∧ Odd (orderOf x)} : Set G) := by
    rw [Subgroup.mem_normalizer_iff] at hg
    rw [Subgroup.mem_set_normalizer_iff]
    intro x
    simp only [Set.mem_ofPred_eq, ClassicalInvolution.Asc77.orderOf_conj_mul_inv_eq]
    rw [← hg x]
  exact Subgroup.normalizer_le_normalizer_closure _ h1

theorem sec5b513_twoRes_conjugate (H : Subgroup G) (g : G) :
    twoRes (CFSG.conjugate H g) = CFSG.conjugate (twoRes H) g := by
  unfold twoRes CFSG.conjugate
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Subgroup.mem_map]
  have hord : ∀ x : G, orderOf ((MulAut.conj g⁻¹).toMonoidHom x) = orderOf x := fun x =>
    MulEquiv.orderOf_eq (MulAut.conj g⁻¹) x
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hodd⟩
    exact ⟨x, ⟨hx, by rwa [hord] at hodd⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hodd⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rwa [hord]⟩

theorem sec5b513_conjugate_inf_centralizer (L : Subgroup G) {z x : G}
    (hx : x ∈ centralizer ({z} : Set G)) :
    CFSG.conjugate (L ⊓ centralizer ({z} : Set G)) x =
      CFSG.conjugate L x ⊓ centralizer ({z} : Set G) := by
  ext y
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, Subgroup.mem_inf, Subgroup.mem_inf, ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  refine and_congr_right fun _ => ?_
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hx) y).symm

end CFSG.OddStandard.SmallF3.Omega
