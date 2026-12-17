module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Action.Rat`

Lemmas about notions from `Mathlib.Algebra.Ring.Action.Rat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Pointwise
variable {K : Type} [Field K] {r : ℕ}

theorem single_one_ne_zero (j : Fin r) : (Pi.single j (1 : K) : Fin r → K) ≠ 0 := fun h0 => by
  simpa using congrFun h0 j

end

section

theorem ld_single_ne_zero {r : ℕ} {K : Type} [Field K] (j : Fin r) :
    (Pi.single (Sum.inl j) 1 : Fin r ⊕ Fin r → K) ≠ 0 := fun h => by
  have := congrFun h (Sum.inl j)
  simp at this

lemma leviE0_ne {K : Type} [Field K] :
    (Pi.single (Sum.inl (0 : Fin 3)) (1 : K) : Fin 3 ⊕ Fin 3 → K) ≠ 0 := by
  intro h
  have h1 : (1 : K) = 0 := by
    simpa using congrFun h (Sum.inl (0 : Fin 3))
  exact one_ne_zero h1

section

open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem s16k_single_ne_zero_om {ι : Type} [DecidableEq ι] (i : ι) :
    (Pi.single i 1 : ι → K) ≠ 0 := fun h => by
  have h1 := congrFun h i
  simp at h1

end

section

open Matrix
variable {m : ℕ} {F : Type} [Field F] [Finite F]

omit [Finite F] in
lemma borel86_ud_one_le_of_ne_zero {u : Fin m → F} (hu : u ≠ 0) : 1 ≤ m := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hu
  exact Fin.pos_iff_nonempty.mpr ⟨j⟩

end

section

open Module
variable {K : Type} [Field K] [Finite K]

end

section

variable {K : Type} [Field K] [CharP K 2] [Finite K] {m' : ℕ}

omit [Finite K] [CharP K 2] in
theorem single_zero_ne_zero :
    (Pi.single (0 : Fin (m' + 2)) (1 : K) : Fin (m' + 2) → K) ≠ 0 := by
  intro h
  simpa using congrFun h 0

end

end

end CFSG
