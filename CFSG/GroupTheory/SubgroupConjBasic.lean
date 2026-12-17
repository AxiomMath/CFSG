module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init

public section

namespace CFSG.GroupTheory

open Subgroup

variable {H : Type*} [Group H]

theorem centralizer_zpowers_sup_zpowers (x y : H) :
    Subgroup.centralizer ((Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup H) : Set H) =
      Subgroup.centralizer ({x, y} : Set H) := by
  have h : (Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup H) =
      Subgroup.closure ({x, y} : Set H) := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
    congr 1
  rw [h, Subgroup.centralizer_closure]

end CFSG.GroupTheory
