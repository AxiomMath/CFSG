module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.GetElem
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharP.Two`

Lemmas about notions from `Mathlib.Algebra.CharP.Two` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.sum_range_succ, Finset.sum_range_succ, list_sum_range f n]

theorem odd_geomSum {p q : ℕ} (hop : Odd p) (hoq : Odd q) :
    Odd (∑ i ∈ Finset.range q, p ^ i) := by
  rw [Nat.odd_iff, Finset.sum_nat_mod]
  have h : ∀ i ∈ Finset.range q, p ^ i % 2 = 1 := fun i _ => Nat.odd_iff.1 hop.pow
  rw [Finset.sum_congr rfl h]
  simp [Nat.odd_iff.1 hoq]

theorem onSeven_list_sum_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ a ∈ Finset.range m, f a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_filter_range (m : ℕ) (p : ℕ → Bool) (h : ℕ → ℕ) :
    (((List.range m).filter p).map h).sum = ∑ c ∈ Finset.range m, if p c = true then h c else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    cases hp : p m <;> simp [hp]

theorem sum_range_eq_list (f : ℕ → ℕ) (n : ℕ) :
    ∑ c ∈ Finset.range n, f c = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

section

theorem list_sum_eq (m : List ℕ) :
    m.sum = ∑ j ∈ Finset.range m.length, m.getD j 0 := by
  induction m with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      omega

theorem odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) :=
  Finset.prod_induction f Odd (fun _ _ ha hb => ha.mul hb) odd_one h

theorem odd_prod {s : Finset ℕ} {g : ℕ → ℕ} (h : ∀ i ∈ s, Odd (g i)) : Odd (∏ i ∈ s, g i) :=
  Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one h

theorem prime_dvd_sum_range {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ ∑ i ∈ Finset.range p, i := by
  have h := Finset.sum_range_id_mul_two p
  have h1 : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
    rw [h]
    exact Dvd.intro _ rfl
  exact (Nat.Coprime.dvd_of_dvd_mul_right ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd))) h1)

end

end CFSG
