module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Span.Defs
import CFSG.Mathlib.RingTheory.ZMod.LocalRing

namespace CFSG.Quasithin.FFC
open Module
open Submodule
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

public theorem notMem_span_singleton {a x : E} (h0 : x ≠ 0) (ha : x ≠ a) : x ∉ span (ZMod 2) {a} := by
  rw [← SetLike.mem_coe, ← Set.singleton_subset_iff, ← span_le]
  intro h
  have hx : x ∈ span (ZMod 2) {a} := h (subset_span rfl)
  rcases (mem_span_singleton_iff).1 hx with h1 | h1
  · exact h0 h1
  · exact ha h1

end CFSG.Quasithin.FFC
