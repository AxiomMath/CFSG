module

public import Std.Data.String.ToNat
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.String.Basic
public import Init.Data.String.Defs
public import Init.Data.String.Length
public import Init.Data.String.Search
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Std.Data.String.ToInt

/-!
# Supplementary lemmas for `Init.Data.String.Search`

Lemmas about notions from `Init.Data.String.Search` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem toNat?_nil : (String.ofList []).toNat? = none :=
  String.toNat?_eq_none (Bool.eq_false_iff.2 fun h => (String.isNat_iff.1 h).1 String.ofList_nil)

section

theorem toInt?_nil : (String.ofList []).toInt? = none := by
  rw [String.toInt?_eq_none_iff]
  apply Bool.eq_false_iff.2
  intro h
  rw [String.isInt_iff] at h
  rcases h with h | ⟨t, ht, -⟩
  · rw [String.isNat_iff] at h
    exact h.1 rfl
  · have e := congrArg String.length ht
    have h1 : ("-" : String).length = 1 := by decide
    have h0 : (String.ofList []).length = 0 := by decide
    simp only [String.length_append, h1, h0] at e
    omega

end

end CFSG
