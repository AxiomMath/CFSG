module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.WithConv`

Lemmas about notions from `Mathlib.Algebra.WithConv` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem odd_prod_pow_sub_one {Q : ℕ} (hQ : Even Q) (hQ2 : 2 ≤ Q) (d : ℕ) :
    Odd (∏ i : Fin d, (Q ^ (d - (i : ℕ)) - 1)) := by
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun i _ => ?_
  have hi : d - (i : ℕ) ≠ 0 := by have := i.2; omega
  have hev : Even (Q ^ (d - (i : ℕ))) := hQ.pow_of_ne_zero hi
  have hpos : 1 ≤ Q ^ (d - (i : ℕ)) := Nat.one_le_pow _ _ (by omega)
  exact Nat.Even.sub_odd hpos hev odd_one

section

lemma eq_sum_single {n : ℕ} (v : Fin n → ℤ) :
    v = ∑ i, v i • Pi.single i (1 : ℤ) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem k0_pi_eq_sum_single (n : ℕ) (v : Fin n → ℤ) :
    v = ∑ i : Fin n, v i • (Pi.single i 1 : Fin n → ℤ) := by
  funext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    simp [Ne.symm hbk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem qtwoDU2_sum_single {n : ℕ} (m : Fin n) (c : ℕ) :
    (∑ x, (Pi.single (M := fun _ => ℕ) m c) x) = c := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ m) h

end

end CFSG
