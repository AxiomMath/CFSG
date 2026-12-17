module

public import Init.Core
public import Init.Data.BEq
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.LawfulHashable
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.GetElem
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Std.Data.HashMap.Basic
public import Std.Data.HashMap.Lemmas

/-!
# Supplementary lemmas for `Std.Data.HashMap.Basic`

Lemmas about notions from `Std.Data.HashMap.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem index_fold {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [Inhabited α]
    (pts : Array α) : ∀ n, (∀ a < n, ∀ b < n, pts[a]! = pts[b]! → a = b) →
      ∀ k < n, ((List.range n).foldl (fun m k => m.insert pts[k]! k)
        (∅ : Std.HashMap α Nat))[pts[k]!]? = some k
  | 0, _ => fun k hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, hinj => by
    intro k hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.HashMap.getElem?_insert]
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_left (beq_self_eq_true _)]
    · have hne : (pts[n]! == pts[k]!) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hkn (hinj k hk n (by omega) e.symm)
      rw [hne]
      exact index_fold pts n (fun a ha b hb e => hinj a (by omega) b (by omega) e) k (by omega)

end CFSG
