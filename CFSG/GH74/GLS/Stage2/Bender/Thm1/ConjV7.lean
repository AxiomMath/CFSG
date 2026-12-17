module

public import CFSG.GH74.GLS.Stage2.Bender.Thm1.Helpers
import CFSG.GroupTheory.ElementaryAbelianTransport
public import CFSG.GH74.GLS.Stage1.Thm6.Prod.Transport

public section

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage12 CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Bg
open scoped commutatorElement

section Transport

variable {G : Type} [Group G]

theorem conjugate_le_LC [Finite G] {z g : G} (hg : g ∈ Cen z) {V : Subgroup G} (h : V ≤ LC z) :
    conjugate V g ≤ LC z := by
  intro w hw
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate] at hw
  have h1 := Stage1.Main.LC_conj_mem (Subgroup.inv_mem _ hg) (h hw)
  have e : g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w := by group
  rwa [e] at h1

theorem isFour_conjugate {V : Subgroup G} (g : G) (h : IVK.IsFourSubgroup V) :
    IVK.IsFourSubgroup (conjugate V g) := by
  have e : ↥V ≃* ↥(conjugate V g) :=
    Subgroup.equivMapOfInjective V (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective
  have : IsElementaryAbelian 2 ↥V := h.1
  refine ⟨Quasithin.H13.NQRigid.isElementaryAbelian_congr e, ?_⟩
  rw [← h.2]
  exact (Nat.card_congr e.toEquiv).symm

theorem autOrd_conjugate {A V : Subgroup G} {g : G} (hg : g ∈ A) :
    AutOrd A (conjugate V g) = AutOrd A V := by
  unfold AutOrd
  rw [GF2Type.CenterFour.cj_centralizer_sub, GF2Type.CenterFour.cj_normalizer]
  have hinj : Function.Injective (MulAut.conj g⁻¹).toMonoidHom := (MulAut.conj g⁻¹).injective
  have hA := Quasithin.H13.conjugate_eq_self_of_mem hg
  have e : ∀ X : Subgroup G, conjugate X g ⊓ A = conjugate (X ⊓ A) g := fun X => by
    have h1 : conjugate (X ⊓ A) g = conjugate X g ⊓ conjugate A g := Subgroup.map_inf_eq _ _ _ hinj
    rw [h1, hA]
  rw [e, e]
  exact Subgroup.relIndex_map_map_of_injective _ _ hinj

end Transport

end CFSG.GH74.GLS.Stage2.Bender.Thm1
