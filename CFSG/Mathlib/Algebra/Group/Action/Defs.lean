module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Action.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Action.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem pow_smul_eq_self {G α : Type*} [Group G] [MulAction G α] {g : G} {x : α}
    (h : g • x = x) (n : ℕ) : g ^ n • x = x := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

section

variable {V : Type*} {G : Type*} [Group G] [MulAction G V]

theorem eZpow_fix {x : G} {v : V} (hxv : x • v = v) (n : ℤ) : (x ^ n) • v = v := by
  have hxiv : x⁻¹ • v = v := by rw [inv_smul_eq_iff]; exact hxv.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, mul_smul, hxv, ih]
  | pred i ih => rw [zpow_sub_one, mul_smul, hxiv, ih]

end

end CFSG
