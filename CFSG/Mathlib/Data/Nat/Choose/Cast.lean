module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Choose.Cast`

Lemmas about notions from `Mathlib.Data.Nat.Choose.Cast` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {G : Type*} [Group G]

theorem mul_pow_class_two {a b c : G}
    (hc : b * a = a * b * c) (hca : Commute c a) (hcb : Commute c b) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * c ^ n.choose 2 := by
  have hbk : ∀ k : ℕ, b ^ k * a = a * b ^ k * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b ^ (k + 1) * a = b * (b ^ k * a) := by rw [pow_succ', mul_assoc]
        _ = b * (a * b ^ k * c ^ k) := by rw [ih]
        _ = (b * a) * b ^ k * c ^ k := by group
        _ = a * b * c * b ^ k * c ^ k := by rw [hc]
        _ = a * b * (c * b ^ k) * c ^ k := by group
        _ = a * b * (b ^ k * c) * c ^ k := by rw [(hcb.pow_right k).eq]
        _ = a * b ^ (k + 1) * c ^ (k + 1) := by rw [pow_succ' b k, pow_succ' c k]; group
  induction n with
  | zero => simp
  | succ n ih =>
    have hT : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have e1 : c ^ n.choose 2 * a = a * c ^ n.choose 2 := (hca.pow_left _).eq
    have e2 : c ^ n.choose 2 * b = b * c ^ n.choose 2 := (hcb.pow_left _).eq
    have e3 : c ^ n * b = b * c ^ n := (hcb.pow_left _).eq
    rw [pow_succ, ih, hT, pow_add c n (n.choose 2)]
    calc a ^ n * b ^ n * c ^ n.choose 2 * (a * b)
        = a ^ n * b ^ n * (c ^ n.choose 2 * a) * b := by group
      _ = a ^ n * (b ^ n * a) * (c ^ n.choose 2 * b) := by rw [e1]; group
      _ = a ^ n * (a * b ^ n * c ^ n) * (b * c ^ n.choose 2) := by rw [hbk, e2]
      _ = a ^ n * a * b ^ n * (c ^ n * b) * c ^ n.choose 2 := by group
      _ = a ^ n * a * b ^ n * (b * c ^ n) * c ^ n.choose 2 := by rw [e3]
      _ = a ^ (n + 1) * b ^ (n + 1) * (c ^ n * c ^ n.choose 2) := by
        rw [pow_succ a n, pow_succ b n]; group

end

end CFSG
