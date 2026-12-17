module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.Algebra.Order.Ring.Units`

Lemmas about notions from `Mathlib.Algebra.Order.Ring.Units` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped commutatorElement in
open Multiplicative in
theorem toAdd_conj_eq {G : Type} [Group G] {E V Z : Subgroup G}
    {F : Type} [Field F] (hZV : Z ≤ V) (hcent : ⁅E, V⁆ ≤ Z)
    {β₂ : ↥V →* Multiplicative (Fin 2 → F)} (hβ₂ker : β₂.ker = Z.subgroupOf V)
    (a : ↥E) (z : ↥V) (hmem : (a : G) * (z : G) * (a : G)⁻¹ ∈ V) :
    toAdd (β₂ ⟨(a : G) * (z : G) * (a : G)⁻¹, hmem⟩) = toAdd (β₂ z) := by
  have hZ : ⁅(a : G), (z : G)⁆ ∈ Z :=
    hcent (Subgroup.commutator_mem_commutator a.2 z.2)
  have hker : (⟨⁅(a : G), (z : G)⁆, hZV hZ⟩ : ↥V) ∈ β₂.ker := by
    rw [hβ₂ker, Subgroup.mem_subgroupOf]
    exact hZ
  have heq : (⟨(a : G) * (z : G) * (a : G)⁻¹, hmem⟩ : ↥V) =
      (⟨⁅(a : G), (z : G)⁆, hZV hZ⟩ : ↥V) * z := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, commutatorElement_def]
    group
  rw [heq, map_mul, toAdd_mul, MonoidHom.mem_ker.mp hker, toAdd_one, zero_add]

end CFSG
