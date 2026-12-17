module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib

namespace CFSG.FeitThompson.Proofs
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem subgroupOf_le_centralizer_subgroupOf {A B M : Subgroup G}
    (h : A ≤ centralizer (B : Set G)) :
    A.subgroupOf M ≤ centralizer ((B.subgroupOf M : Subgroup ↥M) : Set ↥M) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  exact Subtype.ext ((Subgroup.mem_centralizer_iff.1 (h hx)) (g : G) hg)

end CFSG.FeitThompson.Proofs
