module

public import Init.Core
public import Init.Data.Bool
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Init.Task`

Lemmas about notions from `Init.Task` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem foldr_bits (g : Nat → Nat) (L : List Nat) (k : Nat) :
    (L.foldr (fun i acc => Nat.lor (g i) acc) 0).testBit k = L.any (fun i => (g i).testBit k) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons, List.any_cons, ← ih]
    exact Nat.testBit_or _ _ _

theorem testBit_foldr_or (g : Nat → Nat) (k : Nat) : ∀ (l : List Nat),
    (l.foldr (fun c s => s ||| (1 <<< g c)) 0).testBit k = true ↔ ∃ c ∈ l, g c = k
  | [] => by simp
  | c :: l => by
    rw [List.foldr_cons, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      testBit_foldr_or g k l, decide_eq_true_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_comm

end CFSG

end

namespace CFSG.KS.SporSch.C11

public theorem full_cover (g : Nat → Nat) {N : Nat}
    (h : (List.range N).foldr (fun c s => s ||| (1 <<< g c)) 0 = (1 <<< N) - 1) :
    ∀ k < N, ∃ c < N, g c = k := by
  intro k hk
  have hb : ((List.range N).foldr (fun c s => s ||| (1 <<< g c)) 0).testBit k = true := by
    rw [h, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    simpa using hk
  obtain ⟨c, hc, e⟩ := (testBit_foldr_or g k _).1 hb
  exact ⟨c, List.mem_range.1 hc, e⟩

end CFSG.KS.SporSch.C11
