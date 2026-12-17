module
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.PropLemmas


/-!
# Supplementary lemmas for `Init.Data.String.Bootstrap`

Lemmas about notions from `Init.Data.String.Bootstrap` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem ascii_of_all {cs : List Char} (h : cs.all (fun c => decide (c.toNat < 128)) = true) :
    ∀ c ∈ cs, c.toNat < 128 := by
  simpa using h

theorem colon_eq : (":" : String) = String.singleton ':' := by decide

theorem comma_eq : ("," : String) = String.singleton ',' := by decide

theorem nl_eq : ("\n" : String) = String.singleton '\n' := by decide

theorem semi_eq : (";" : String) = String.singleton ';' := by decide

theorem space_eq : (" " : String) = String.singleton ' ' := by decide

section

theorem certificate17023 :  ∀ i j : Fin 7, 2 ≤ i.val → i < j →
    (i = 2 ∧ j = 3) ∨ [0, 1, 2, 3, i, j].Nodup ∨
      ∃ k l : Fin 7, [0, 1, 2, 3, k, l].Nodup ∧ [0, 1, i, j, k, l].Nodup  := by
  decide +kernel

end

end CFSG
