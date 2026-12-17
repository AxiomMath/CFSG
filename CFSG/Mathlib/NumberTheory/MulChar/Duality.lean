module

public import Init.Data.NeZero
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.MulChar.Duality`

Lemmas about notions from `Mathlib.NumberTheory.MulChar.Duality` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem complex_hasEnoughRootsOfUnity (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n := by
  exact HasEnoughRootsOfUnity.of_card_le (R := ℂ) (n := n)
    (Complex.card_rootsOfUnity n).ge

end CFSG
