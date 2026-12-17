module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Topology.Defs.Basic
import TauCeti.Algebra.Group.Subgroup.Map

namespace CFSG
open Subgroup
variable {K : Type*} [Group K] [Finite K]

omit [Finite K] in
public theorem mem_normalizer_iff_map {S : Subgroup K} {y : K} :
    y ∈ normalizer (S : Set K) ↔ S.map (MulAut.conj y).toMonoidHom = S :=
  Subgroup.mem_normalizer_iff_map_conj_eq

end CFSG

namespace CFSG
open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Fintype G] {L : Subgroup G} {H : Subgroup G} [Fintype ↥L]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
omit [Fintype G] [Fintype ↥L] in
public theorem subgroupOf_ne_bot_of_ne_bot (hHL : H ≤ L) (hHbot : H ≠ ⊥) : H.subgroupOf L ≠ ⊥ := by
  intro h
  rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.2 hHL] at h
  exact hHbot h

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] [Finite Γ₁] [Finite Γ₂] {f : Γ₁ →* Γ₂}

omit [Finite Γ₁] [Finite Γ₂] in
public lemma closure_singleton_map (z : Γ₁) : closure {f z} = (closure {z}).map f := by
  rw [MonoidHom.map_closure]
  congr 1
  simp

end CFSG
