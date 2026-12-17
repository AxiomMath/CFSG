module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Closure

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_sup_of_mem {A B : Subgroup G} {g : G} (hA : g ∈ normalizer (A : Set G))
    (hB : g ∈ normalizer (B : Set G)) : g ∈ normalizer ((A ⊔ B : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at hA hB ⊢
  rw [Subgroup.map_sup, hA, hB]

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem mem_sup_of_forall_commute {A C : Subgroup H} (hcomm : ∀ a ∈ A, ∀ c ∈ C, a * c = c * a)
    {y : H} : y ∈ A ⊔ C ↔ ∃ a ∈ A, ∃ c ∈ C, a * c = y := by
  have hc : ∀ (a : A) (c : C), Commute (A.subtype a) (C.subtype c) := fun a c => hcomm a a.2 c c.2
  have hrange := MonoidHom.noncommCoprod_range A.subtype C.subtype hc
  rw [range_subtype, range_subtype] at hrange
  rw [← hrange]
  constructor
  · rintro ⟨⟨a, c⟩, rfl⟩
    exact ⟨a, a.2, c, c.2, rfl⟩
  · rintro ⟨a, ha, c, hc', rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨c, hc'⟩), rfl⟩

end CFSG

namespace CFSG
open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem sixK_mem_cent_iff {z x : G} : x ∈ centralizer ({z} : Set G) ↔ z * x = x * z := by
  rw [Subgroup.mem_centralizer_iff]
  simp

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_inf_of {A B X : Subgroup G} (hA : X ≤ normalizer (A : Set G))
    (hB : X ≤ normalizer (B : Set G)) : X ≤ normalizer ((A ⊓ B : Subgroup G) : Set G) := by
  intro x hx
  refine mem_normalizer_iff.mpr fun y => ?_
  exact and_congr (mem_normalizer_iff.mp (hA hx) y) (mem_normalizer_iff.mp (hB hx) y)

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem keyRR_mem_sup_of_comm {A B : Subgroup K} (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∀ x ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let T : Subgroup K :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        obtain ⟨a', ha', b', hb', rfl⟩ := hy
        refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
        have e : b * a' = a' * b := (hAB a' ha' b hb).symm
        calc a * b * (a' * b') = a * (b * a') * b' := by simp only [mul_assoc]
          _ = a * (a' * b) * b' := by rw [e]
          _ = a * a' * (b * b') := by simp only [mul_assoc]
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
      inv_mem' := fun {x} hx => by
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, by rw [hAB a ha b hb, mul_inv_rev]⟩ }
  have hle : A ⊔ B ≤ T :=
    sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, by simp⟩)
      (fun b hb => ⟨1, A.one_mem, b, hb, by simp⟩)
  intro x hx
  exact hle hx

end CFSG
