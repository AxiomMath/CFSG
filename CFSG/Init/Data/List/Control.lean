module
public import Init.Control.Basic
public import Init.Control.Id
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Control
public import Init.Data.List.Lemmas
public import Init.Data.List.Monadic
public import Init.Data.Nat.Basic
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Data.List.Control`

Lemmas about notions from `Init.Data.List.Control` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem forIn_range'_yield {β : Type} (n s : Nat) (init : β) (f : Nat → β → Id (ForInStep β))
    (P : Nat → β → Prop)
    (h : ∀ j < n, ∀ b, P j b → ∃ b', f (s + j) b = pure (ForInStep.yield b') ∧ P (j + 1) b')
    (h0 : P 0 init) : P n (Id.run (forIn (List.range' s n) init f)) := by
  induction n generalizing s init P with
  | zero => simpa using h0
  | succ n ih =>
    obtain ⟨b', hb, hP⟩ := h 0 (by omega) init h0
    rw [Nat.add_zero] at hb
    rw [List.range'_succ, List.forIn_cons, hb]
    have := ih (s + 1) b' (fun j b => P (j + 1) b) (fun j hj b hbj => by
      obtain ⟨b'', e, p⟩ := h (j + 1) (by omega) b hbj
      exact ⟨b'', by rw [show s + 1 + j = s + (j + 1) by omega]; exact e, p⟩) hP
    simpa using this

theorem forIn_yield {β : Type} (g : β → Nat → β) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ a b, f a b = ForInStep.yield (g b a)) :
    ∀ (l : List Nat) (init : β), forIn (m := Id) l init f = l.foldl g init
  | [], _ => rfl
  | a :: l, init => by
    rw [List.forIn_cons, hf]
    exact forIn_yield g f hf l (g init a)

theorem forIn_yieldL {α β : Type} (g : β → α → β) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, f a b = ForInStep.yield (g b a)) :
    ∀ (l : List α) (init : β), forIn (m := Id) l init f = l.foldl g init
  | [], _ => rfl
  | a :: l, init => by
    rw [List.forIn_cons, hf]
    exact forIn_yieldL g f hf l (g init a)

theorem forIn_yield_foldl {σ : Type} (g : σ → Nat → σ) (f : Nat → σ → Id (ForInStep σ))
    (hf : ∀ h s, f h s = pure (.yield (g s h))) :
    ∀ (l : List Nat) (init : σ), (forIn l init f : Id σ) = pure (l.foldl g init) := by
  intro l
  induction l with
  | nil => intro init; rfl
  | cons a l ih =>
    intro init
    rw [List.forIn_cons, hf, List.foldl_cons]
    exact ih _

theorem wt7_forIn_flag (q : Nat → Bool) (b : Bool) (L : List Nat) :
    forIn L ((none : Option Bool), ()) (fun i _ => if q i = true then
        (pure (ForInStep.done ((some b : Option Bool), ())) : Id (ForInStep (Option Bool × Unit)))
      else pure (ForInStep.yield ((none : Option Bool), ()))) =
    (pure (if L.any q = true then ((some b : Option Bool), ()) else ((none : Option Bool), ())) :
      Id (Option Bool × Unit)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.forIn_cons, List.any_cons]
    by_cases ha : q a = true
    · simp [ha]
    · simp only [ha, Bool.false_or] at ih ⊢
      simp [ih]

section

theorem forIn_invS {β : Type} (R : Nat → β → Prop) (E : Nat)
    (f : Nat → β → Id (ForInStep β))
    (hf : ∀ j b, j < E → R j b → ∃ b', f j b = pure (.yield b') ∧ R (j + 1) b') :
    ∀ k a (init : β), a + k ≤ E → R a init → R (a + k) (forIn (List.range' a k) init f)
  | 0, _, _, _, h => h
  | k + 1, a, init, hE, h => by
    obtain ⟨b', hb, hR⟩ := hf a init (by omega) h
    rw [List.range'_succ, List.forIn_cons, hb]
    have e : a + (k + 1) = a + 1 + k := by omega
    rw [e]
    exact forIn_invS R E f hf k (a + 1) b' (by omega) hR

theorem forIn_range_inv {β : Type} (P : Nat → β → Prop) (Q : β → Prop) (E : Nat)
    (f : Nat → β → Id (ForInStep β))
    (hf : ∀ h b, h < E → P h b →
      (∃ b', f h b = pure (.yield b') ∧ P (h + 1) b') ∨ (∃ b', f h b = pure (.done b') ∧ Q b'))
    (hE : ∀ b, P E b → Q b) :
    ∀ k a (init : β), a + k = E → P a init → Q (forIn (List.range' a k) init f)
  | 0, a, init, hk, h => by
    have e : a = E := hk
    subst e
    exact hE init h
  | k + 1, a, init, hk, h => by
    rcases hf a init (by omega) h with ⟨b', hb, hP⟩ | ⟨b', hb, hQ⟩
    · rw [List.range'_succ, List.forIn_cons, hb]
      exact forIn_range_inv P Q E f hf hE k (a + 1) b' (by omega) hP
    · rw [List.range'_succ, List.forIn_cons, hb]
      exact hQ

theorem forIn_rel {β γ : Type} (Rl : Nat → β → γ → Prop)
    (f : Nat → β → Id (ForInStep β)) (g : Nat → γ → Id (ForInStep γ))
    (h : ∀ x b c, Rl x b c → ∃ b' c', f x b = pure (ForInStep.yield b') ∧
      g x c = pure (ForInStep.yield c') ∧ Rl (x + 1) b' c') :
    ∀ (n s : Nat) (b : β) (c : γ), Rl s b c →
      Rl (s + n) (Id.run (forIn (List.range' s n) b f)) (Id.run (forIn (List.range' s n) c g)) := by
  intro n
  induction n with
  | zero => intro s b c h0; exact h0
  | succ n ih =>
    intro s b c h0
    obtain ⟨b', c', hf, hg, h1⟩ := h s b c h0
    rw [List.range'_succ, List.forIn_cons, List.forIn_cons, hf, hg]
    have := ih (s + 1) b' c' h1
    rw [show s + (n + 1) = s + 1 + n by omega]
    exact this

theorem forIn_yield_inv {α β : Type} (l0 : List α) (R : List α → β → Prop) (g : α → β → β)
    (hg : ∀ pre a b, a ∈ l0 → R pre b → R (pre ++ [a]) (g a b)) :
    ∀ (l pre : List α) (b : β), (∀ a ∈ l, a ∈ l0) → R pre b →
      R (pre ++ l) (forIn (m := Id) l b fun a b => pure (ForInStep.yield (g a b)))
  | [], pre, b, _, h => by
    rw [List.append_nil, List.forIn_nil]
    exact h
  | a :: l, pre, b, hl, h => by
    rw [List.forIn_cons]
    have := forIn_yield_inv l0 R g hg l (pre ++ [a]) (g a b) (fun x hx => hl x (by simp [hx]))
      (hg pre a b (hl a (by simp)) h)
    rw [List.append_assoc, List.singleton_append] at this
    exact this

end

end CFSG

end

namespace CFSG.KC.Fi22Snd

public theorem push_get_lt {a : Array Nat} {y i : Nat} (h : i < a.size) :
    (a.push y)[i]! = a[i]! := by
  rw [getElem!_pos (a.push y) i (by simp; omega), Array.getElem_push_lt h, getElem!_pos a i h]

end CFSG.KC.Fi22Snd
