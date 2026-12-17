module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Simproc
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Data.Fin.Parity`

Lemmas about notions from `Mathlib.Data.Fin.Parity` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_in_out {J₀ : Finset (Fin 4)} (hJ : Odd J₀.card) :
    ∃ a b : Fin 4, a ∈ J₀ ∧ b ∉ J₀ := by
  have hle : J₀.card ≤ 4 := by simpa using J₀.card_le_univ
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < J₀.card by obtain ⟨m, hm⟩ := hJ; omega)
  have hc : J₀ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    obtain ⟨m, hm⟩ := hJ
    omega
  obtain ⟨b, hb⟩ := hc
  exact ⟨a, b, ha, Finset.mem_compl.1 hb⟩

theorem two_isUnit {m : ℕ} (hm : Odd m) : IsUnit (2 : ZMod m) := by
  have h := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  exact_mod_cast h

theorem zmod_odd_two_mul_eq_zero {n : ℕ} (hn : Odd n) {k : ZMod n} (h : 2 * k = 0) : k = 0 := by
  obtain ⟨m, hm⟩ := hn
  have h0 : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by
    rw [← hm]
    exact ZMod.natCast_self n
  push_cast at h0
  linear_combination k * h0 - (m : ZMod n) * h

section

theorem eq_one_zmod_of_sq_eq_one_odd {m : ℕ} (hm : Odd m)
    {z : Multiplicative (ZMod m)} (hz : z ^ 2 = 1) : z = 1 := by
  let y : ZMod m := Multiplicative.toAdd z
  have hy : (2 : ZMod m) * y = 0 := by
    have h := congrArg Multiplicative.toAdd hz
    simpa [y, pow_two, two_mul] using h
  have hunit : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  have hy0 : y = 0 := (hunit.mul_right_eq_zero).mp hy
  simpa [y] using congrArg Multiplicative.ofAdd hy0

theorem two_mul_half_zmod {M : ℕ} (hM : Odd M) :
    (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M) = 1 := by
  obtain ⟨j, rfl⟩ := hM
  have h1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  rw [h1]
  have h2 : (2 : ZMod (2 * j + 1)) * ((j + 1 : ℕ) : ZMod (2 * j + 1)) =
      (((2 * j + 1 : ℕ) : ZMod (2 * j + 1)) + 1) := by
    push_cast
    ring
  rw [h2, ZMod.natCast_self, zero_add]

theorem two_pow_e_eq_one (e : ℕ) (_he : Odd e) : (2 : ZMod (2 ^ e - 1)) ^ e = 1 := by
  have hle : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  calc (2 : ZMod (2 ^ e - 1)) ^ e = ((2 ^ e : ℕ) : ZMod (2 ^ e - 1)) := by
        push_cast
        ring
    _ = (((2 ^ e - 1 : ℕ)) : ZMod (2 ^ e - 1)) + 1 := by
        rw [← Nat.sub_add_cancel hle]
        push_cast
        ring
    _ = 1 := by
        rw [ZMod.natCast_self]
        ring

section

open Finset
variable {m : ℕ}

theorem two_mul_ne_zero_of_odd (hm : Odd m) {s : ZMod m} (hs : s ≠ 0) : 2 * s ≠ 0 := by
  have hc : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hm
  intro h
  apply hs
  have hu : IsUnit (2 : ZMod m) := by
    have := (ZMod.unitOfCoprime 2 hc).isUnit
    simpa using this
  exact (hu.mul_right_eq_zero).1 h

end

end

end CFSG
