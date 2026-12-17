module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CFSG.Mathlib.NumberTheory.LucasPrimality

namespace CFSG.Sporadic.ThSchreier

public theorem finrank_span_pair_of_ne {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {u v : M}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u, v}) = 2 := by
  have h := finrank_span_eq_card (linearIndependent_pair_zmod_two hu hv huv)
  rw [Fintype.card_fin] at h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h

end CFSG.Sporadic.ThSchreier
