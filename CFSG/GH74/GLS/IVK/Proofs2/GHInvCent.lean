module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.Finite
public import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.GLS.IVK.GHInv

open Subgroup

@[expose] noncomputable def centralizerEquiv {A B : Type*} [Group A] [Group B] (φ : A ≃* B) (a : A)
    (b : B) (h : φ a = b) : ↥(centralizer ({a} : Set A)) ≃* ↥(centralizer ({b} : Set B)) :=
  (Subgroup.equivMapOfInjective _ φ.toMonoidHom φ.injective).trans
    (MulEquiv.subgroupCongr ((map_centralizer_singleton_eq φ a).trans (by rw [h])))

theorem coe_centralizerEquiv {A B : Type*} [Group A] [Group B] (φ : A ≃* B) (a : A) (b : B)
    (h : φ a = b) (x : ↥(centralizer ({a} : Set A))) :
    ((centralizerEquiv φ a b h x : ↥(centralizer ({b} : Set B))) : B) = φ (x : A) := rfl

end CFSG.GH74.GLS.IVK.GHInv
