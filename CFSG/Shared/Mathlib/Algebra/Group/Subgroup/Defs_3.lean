module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.OddStandard.AltStdSmall4
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem mem_normalizer_of_mem_centralizer {X : Subgroup G} (hX : X ≤ L) {g : G}
    (hg : g ∈ centralizer (L : Set G)) : g ∈ normalizer (X : Set G) := by
  refine mem_normalizer_of_conj' (fun x hx => ?_) (fun x hx => ?_)
  · rw [← mem_centralizer_iff.1 hg x (hX hx), mul_inv_cancel_right]
    exact hx
  · rw [← mem_centralizer_iff.1 (inv_mem hg) x (hX hx), inv_mul_cancel_right]
    exact hx

end CFSG.OddStandard.AltStdSmall4
