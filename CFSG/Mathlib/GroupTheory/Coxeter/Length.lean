module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.GroupTheory.Coxeter.Length
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coxeter.Length`

Lemmas about notions from `Mathlib.GroupTheory.Coxeter.Length` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma l04fFRC_card_coxeterG2 : Nat.card (CoxeterMatrix.G₂).Group = 12 := by
  let cs := (CoxeterMatrix.G₂).toCoxeterSystem
  have hs : cs.simple 0 * cs.simple 0 = 1 := cs.simple_mul_simple_self 0
  have ht : cs.simple 1 * cs.simple 1 = 1 := cs.simple_mul_simple_self 1
  have hs1 : cs.simple 0 ≠ 1 := cs.simple_ne_one 0
  have ht1 : cs.simple 1 ≠ 1 := cs.simple_ne_one 1
  have hn : orderOf (cs.simple 0 * cs.simple 1) = 6 := by
    rw [cs.orderOf_simple_mul_simple]; decide
  have hgen : Subgroup.closure ({cs.simple 0, cs.simple 1} : Set (CoxeterMatrix.G₂).Group) = ⊤ := by
    rw [← cs.subgroupClosure_range_simple]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, hx.symm⟩
      · exact ⟨1, hx.symm⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      have hi' : i = 0 ∨ i = 1 := by
        have h : i.val = 0 ∨ i.val = 1 := by omega
        rcases h with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi' with rfl | rfl <;> simp
  have e : DihedralGroup 6 ≃* (CoxeterMatrix.G₂).Group :=
    TauCeti.dihedralGroupMulEquiv (s := cs.simple 0) (t := cs.simple 1) (n := 6)
      hs ht hs1 ht1 hn hgen
  calc Nat.card (CoxeterMatrix.G₂).Group = Nat.card (DihedralGroup 6) :=
        (Nat.card_congr e.toEquiv).symm
    _ = 12 := by rw [DihedralGroup.nat_card]

theorem orderOf_mk_congr {ι : Type*} {S T : Set (FreeGroup ι)} (h : S = T)
    (x : FreeGroup ι) : orderOf (PresentedGroup.mk S x) = orderOf (PresentedGroup.mk T x) := by
  subst h; rfl

end CFSG
