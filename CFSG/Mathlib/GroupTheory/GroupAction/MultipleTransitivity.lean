module

public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Order.CompletePartialOrder

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.MultipleTransitivity`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.MultipleTransitivity` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem center_eq_bot_of_two_pretransitive
    {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (h2 : MulAction.IsMultiplyPretransitive G X 2)
    (hcard : 3 ≤ Nat.card X) :
    Subgroup.center G = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  apply Subgroup.mem_bot.mpr
  apply (@FaithfulSMul.eq_of_smul_eq_smul G X _
    (inferInstance : FaithfulSMul G X) z (1 : G))
  intro x
  by_contra hzx
  have hpair : ({x, z • x} : Set X).ncard = 2 :=
    Set.ncard_pair (show x ≠ z • x by
      intro h
      apply hzx
      simpa using h.symm)
  have hlt : ({x, z • x} : Set X).ncard < (Set.univ : Set X).ncard := by
    rw [hpair, Set.ncard_univ]
    omega
  obtain ⟨y, hy⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  have hyx : y ≠ x := by
    intro h
    exact hy.2 (by simp [h])
  obtain ⟨g, hgx, hgy⟩ :=
    (MulAction.is_two_pretransitive_iff.mp h2) hzx hyx
  have hfix : g • (z • x) = z • x := by
    calc
      g • (z • x) = (g * z) • x := by rw [smul_smul]
      _ = (z * g) • x := by rw [Subgroup.mem_center_iff.mp hz g]
      _ = z • (g • x) := by rw [smul_smul]
      _ = z • x := by simpa using congrArg (fun q : X => z • q) hgy
  exact hy.2 (by simp [hgx.symm.trans hfix])

end CFSG
