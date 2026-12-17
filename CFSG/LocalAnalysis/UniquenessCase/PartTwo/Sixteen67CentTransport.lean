module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small

open Subgroup

theorem isCyclic_centralizer_singleton_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (x : G) (h : IsCyclic (centralizer ({x} : Set G))) :
    IsCyclic (centralizer ({e x} : Set H)) := by
  rw [centralizer_singleton_mulEquiv]
  exact isCyclic_of_surjective (e.toMonoidHom.subgroupMap (centralizer ({x} : Set G)))
    (MonoidHom.subgroupMap_surjective _ _)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small
