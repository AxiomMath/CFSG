module

public import Init.Data.String.Basic
public import Init.Data.String.Bootstrap

/-!
# Supplementary lemmas for `Init.Data.String.Basic`

Lemmas about notions from `Init.Data.String.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

open String in
theorem sp_get0 : Pos.Raw.get " " 0 = ' ' := rfl

open String in
theorem sp_next0 : Pos.Raw.next " " 0 = ⟨1⟩ := rfl

end CFSG
