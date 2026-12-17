module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Supplementary lemmas for `Mathlib.Data.Sym.NatCard`

Lemmas about notions from `Mathlib.Data.Sym.NatCard` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem f4fr_sum_single (n : ℕ) {p : ℕ} (c : Fin n → ZMod p) :
    (∑ j, c j • (Pi.single j 1 : Fin n → ZMod p)) = c := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    have h0 : (Pi.single b (1 : ZMod p) : Fin n → ZMod p) i = 0 := by
      rw [Pi.single_apply, ite_eq_right (Ne.symm hbi)]
    rw [Pi.smul_apply, h0, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma pjc_sum_smul_single {p : ℕ} (x : Fin 8 → ZMod p) :
    (∑ j, x j • Pi.single j (1 : ZMod p)) = x := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne (Ne.symm hk), smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma pxe_sum_single {p n : ℕ} (a : Fin n → ZMod p) :
    (∑ i : Fin n, a i • (Pi.single i (1 : ZMod p) : Fin n → ZMod p)) = a := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end CFSG
