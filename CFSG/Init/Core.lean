module
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Core`

Lemmas about notions from `Init.Core` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem bIfT_iff (a b : Bool) : Bool.rec (motive := fun _ => Bool) b true a = true ↔ a = true ∨ b = true := by
  cases a <;> simp

theorem bIf_iff (c t e : Bool) : Bool.rec (motive := fun _ => Bool) e t c = true ↔
    (c = true ∧ t = true) ∨ (c = false ∧ e = true) := by
  cases c <;> simp

theorem bNot_true {a : Bool} : Bool.rec (motive := fun _ => Bool) true false a = true ↔ a = false := by
  cases a <;> simp

theorem band_true {a b : Bool} : Bool.rec (motive := fun _ => Bool) false b a = true ↔
    a = true ∧ b = true := by cases a <;> simp

theorem beqF_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem beq_eq_true {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

theorem beq_symm {α : Type} [BEq α] [LawfulBEq α] (x y : α) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h
    rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem ble_gl {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

theorem ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  rw [Nat.ble_eq]

theorem cases_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  revert i j k l; decide

theorem eq_of_four {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (x : Fin 4) : x = p ∨ x = q ∨ x = r ∨ x = s := by
  revert p q r s x
  decide

theorem eq_or_eq_or_eq_of_distinct : ∀ i j k x : Fin 3, i ≠ j → i ≠ k → j ≠ k → x = i ∨ x = j ∨ x = k := by
  decide

theorem exists_ne_ne_fin_six : ∀ i j : Fin 6, ∃ l : Fin 6, l ≠ i ∧ l ≠ j := by
  decide

theorem exists_ne_ne_five : ∀ a b : Fin 5, ∃ k : Fin 5, k ≠ a ∧ k ≠ b := by decide

theorem exists_other_two : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j := by decide

theorem ffOutFF6PI1X_exists_two :
    ∀ i j : Fin 5, i ≠ j →
      ∃ k l : Fin 5, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  decide

theorem fin3_cases3 : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ y, y = i ∨ y = j ∨ y = k := by
  decide

theorem fin3_cover : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ l, l = i ∨ l = j ∨ l = k := by
  decide

theorem fin3_third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  decide

theorem fin_four_cover : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d := by decide

theorem fin_two_eq : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide

theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, Nat.beq_eq.mpr⟩

theorem nbeq_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := Nat.ne_of_beq_eq_false h

theorem ne_of_bIf {a b : Nat} (h : Bool.rec (motive := fun _ => Bool) true false (Nat.beq a b) = true) :
    a ≠ b := fun e => by
  rw [e, Nat.beq_refl] at h
  exact absurd h (by decide)

theorem recAll2_iff (p q : Nat → Bool) : ∀ n : Nat,
    Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && p k && q k) n = true ↔
      ∀ k < n, p k = true ∧ q k = true
  | 0 => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | n + 1 => by
    have e : Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && p k && q k) (n + 1) =
        (Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && p k && q k) n && p n && q n) :=
      rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, recAll2_iff p q n]
    constructor
    · rintro ⟨⟨h, hp⟩, hq⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h k hk
      · exact ⟨hp, hq⟩
    · intro h
      exact ⟨⟨fun k hk => h k (by omega), (h n (by omega)).1⟩, (h n (by omega)).2⟩

theorem u3f_exists_third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by
  decide

theorem u62lb_phi_exists_fifth (a b c d : Fin 6) : ∃ l : Fin 6, l ≠ a ∧ l ≠ b ∧ l ≠ c ∧ l ≠ d := by
  revert a b c d
  decide +kernel

section

theorem ae8d_three_points : ∀ a : Fin 6, ∃ b b' : Fin 6, b ≠ a ∧ b' ≠ a ∧ b ≠ b' := by
  decide

theorem bAnd_eq_true (a b : Bool) :
    Bool.rec (motive := fun _ => Bool) false b a = true ↔ a = true ∧ b = true := by
  cases a <;> simp

theorem bIf_not_iff (a b : Bool) :
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false b) b a = true ↔
    (a = true ↔ b = true) := by
  cases a <;> cases b <;> simp

theorem bNot_eq_true (c : Bool) : Bool.rec (motive := fun _ => Bool) true false c = true ↔ c = false := by
  cases c <;> simp

theorem bnot_true4202 {b : Bool} : (!b) = true ↔ b = false := by
  cases b <;> simp

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem eq_mul_addF {n q s k : Nat} (hs : s < n) :
    q * n + s = k ↔ q = k / n ∧ s = k % n := by
  have hn : 0 < n := by omega
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hs, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  · rintro ⟨rfl, rfl⟩
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k n

theorem exists_complement (i : Fin 3) : ∃ j j' : Fin 3, j ≠ j' ∧ j ≠ i ∧ j' ≠ i := by
  revert i; decide

theorem exists_fin_four_ne (i j l : Fin 4) : ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ l := by
  revert i j l
  decide

theorem exists_fourth_of_three : ∀ j k l : Fin 4, j ≠ k → k ≠ l → j ≠ l →
    ∃ n : Fin 4, n ≠ j ∧ n ≠ k ∧ n ≠ l ∧ ∀ i, i = j ∨ i = k ∨ i = l ∨ i = n := by
  decide

theorem exists_ne_ne_ne (i j n : Fin 6) : ∃ l : Fin 6, l ≠ i ∧ l ≠ j ∧ l ≠ n := by
  revert i j n
  decide

theorem fin4_other : ∀ i a : Fin 4, i ≠ a → ∃ k : Fin 4, k ≠ i ∧ k ≠ a := by
  decide

theorem fin_four_compl_two : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  decide

theorem imp_bool_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

theorem sec5_exists_compl :
    ∀ a b : Fin 4, a ≠ b → ∃ k l : Fin 4, k ≠ l ∧ k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b := by
  decide

end

end CFSG
