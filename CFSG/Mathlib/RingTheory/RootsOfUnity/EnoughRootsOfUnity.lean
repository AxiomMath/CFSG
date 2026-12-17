module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity`

Lemmas about notions from `Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem hasEnoughRootsOfUnity_of_dvd_card_sub_one {F : Type} [Field F] [Finite F]
    {n : ℕ} [NeZero n] (hn : n ∣ Nat.card F - 1) : HasEnoughRootsOfUnity F n := by
  set N := Nat.card F - 1 with hN
  have hNu : Nat.card Fˣ = N := Nat.card_units F
  have hNpos : 0 < N := by
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    omega
  have : NeZero N := ⟨by omega⟩
  have htop : rootsOfUnity N F = ⊤ := by
    ext x
    simp only [mem_rootsOfUnity, Subgroup.mem_top, iff_true]
    rw [← hNu]
    exact pow_card_eq_one'
  have hNcard : N ≤ Nat.card (rootsOfUnity N F) := by
    rw [htop, Subgroup.card_top, hNu]
  have : HasEnoughRootsOfUnity F N := HasEnoughRootsOfUnity.of_card_le hNcard
  exact HasEnoughRootsOfUnity.of_dvd F hn

end CFSG
