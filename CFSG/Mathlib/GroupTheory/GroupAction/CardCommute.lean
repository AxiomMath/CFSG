module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Rank

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.CardCommute`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.CardCommute` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Subgroup in
theorem card_cent_mul {X : Type*} [Group X] [Finite X] (x : X) :
    Nat.card (MulAction.orbit (ConjAct X) x) * Nat.card (centralizer {x} : Subgroup X) =
      Nat.card X := by
  have e : MulAction.stabilizer (ConjAct X) x ≃ (centralizer {x} : Subgroup X) :=
    { toFun := fun c => ⟨ConjAct.ofConjAct c.1, by
        have h := MulAction.mem_stabilizer_iff.1 c.2
        rw [ConjAct.smul_def] at h
        rw [mem_centralizer_singleton_iff]
        rw [mul_inv_eq_iff_eq_mul] at h
        exact h⟩,
      invFun := fun c => ⟨ConjAct.toConjAct c.1, by
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct,
          mul_inv_eq_iff_eq_mul]
        exact mem_centralizer_singleton_iff.1 c.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm,
    Subgroup.card_mul_index, Nat.card_congr ConjAct.ofConjAct.toEquiv]

theorem card_stabilizer_conjAct {G : Type*} [Group G] (x : G) :
    Nat.card (MulAction.stabilizer (ConjAct G) x) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨ConjAct.ofConjAct g.1, ?_⟩
      invFun := fun g => ⟨ConjAct.toConjAct g.1, ?_⟩
      left_inv := fun g => rfl
      right_inv := fun g => rfl }
  · obtain ⟨g, hg⟩ := g
    rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at hg
    exact Subgroup.mem_centralizer_singleton_iff.2 hg
  · obtain ⟨g, hg⟩ := g
    rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct,
      mul_inv_eq_iff_eq_mul]
    exact Subgroup.mem_centralizer_singleton_iff.1 hg

section

variable {G : Type*} [Group G] [Finite G]

theorem card_orbit_conj_eq (r : G) :
    Nat.card (MulAction.orbit (ConjAct G) r) =
      Nat.card G / Nat.card (Subgroup.centralizer ({r} : Set G)) := by
  rw [Nat.card_coe_set_eq]
  have h1 := Subgroup.card_mul_index (MulAction.stabilizer (ConjAct G) r)
  rw [MulAction.index_stabilizer, ← Subgroup.nat_card_centralizer_nat_card_stabilizer] at h1
  have hpos : 0 < Nat.card (Subgroup.centralizer ({r} : Set G)) := Nat.card_pos
  exact (Nat.div_eq_of_eq_mul_right hpos h1.symm).symm

end

end CFSG
