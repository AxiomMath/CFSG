module
public import Init.Core
public import Init.Data.Char.Basic
public import Init.Data.UInt.Lemmas
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Data.Char.Basic`

Lemmas about notions from `Init.Data.Char.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

theorem isDigit_of_le {c : Char} (h1 : 48 ≤ c.toNat) (h2 : c.toNat ≤ 57) : c.isDigit = true := by
  have e : c.toNat = c.val.toNat := rfl
  simp only [Char.isDigit, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq,
    UInt32.le_iff_toNat_le]
  constructor <;> simp <;> omega

section

theorem isDigit_iff (c : Char) : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Char.isDigit
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le]
  rfl

theorem ne_underscore {c : Char} (h : c.isDigit = true) : c ≠ '_' := by
  rintro rfl
  exact absurd h (by decide)

theorem sp_of {c : Char} (h : Nat.beq c.toNat 32 = true) : c = ' ' :=
  Char.ext (UInt32.toNat_inj.mp (by simpa using Nat.eq_of_beq_eq_true h))

theorem ws_false {c : Char} (h : c.isDigit = true) : c.isWhitespace = false := by
  rcases hc : c.isWhitespace with _ | _
  · rfl
  · simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with ((h1 | h1) | h1) | h1 <;> subst h1 <;> exact absurd h (by decide)

end

end CFSG

end

namespace CFSG.KC.ExactGen

public theorem forIn_yield {L : List Char}
    {f : Char → Option Bool × Bool → Id (ForInStep (Option Bool × Bool))}
    (hf : ∀ c ∈ L, ∀ s, f c s = pure (.yield (none, true))) :
    ∀ s, forIn L s f = pure (if L = [] then s else (none, true)) := by
  induction L with
  | nil => intro s; rfl
  | cons c L ih =>
    intro s
    rw [List.forIn_cons, hf c List.mem_cons_self s]
    change forIn L (none, true) f = _
    rw [ih (fun c hc s => hf c (List.mem_cons_of_mem _ hc) s)]
    simp

end CFSG.KC.ExactGen
