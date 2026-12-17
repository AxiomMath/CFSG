module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.RingTheory.Ideal.Span

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Ideal.Span`

Lemmas about notions from `Mathlib.RingTheory.Ideal.Span` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma pslB3bg2_mem_span_one_sub {R : Type*} [CommRing R] {ε : R}
    (hε : IsIdempotentElem ε) (a : R) :
    a * ε = 0 ↔ a ∈ Ideal.span ({1 - ε} : Set R) := by
  constructor
  · intro h
    have ha : a = a * (1 - ε) := by rw [mul_sub, mul_one, h, sub_zero]
    rw [ha]
    exact Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton _))
  · intro ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
    rw [hc, mul_assoc, mul_comm c, ← mul_assoc, IsIdempotentElem.one_sub_mul_self hε,
      zero_mul]

end CFSG
