module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {L : Type*} [Group L]

public theorem mem_normalizer_of_normal {W : Subgroup L} (hW : W.Normal) (g : L) :
    g ∈ normalizer (W : Set L) := by
  rw [Subgroup.normalizer_eq_top_iff.2 hW]; exact mem_top g

end CFSG.FeitThompson

namespace CFSG.Monster.Existence.StdOdd
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_normal {F : Subgroup G} [F.Normal] (g : G) :
    g ∈ normalizer (F : Set G) := by
  rw [Subgroup.normalizer_eq_top]
  exact Subgroup.mem_top g

end CFSG.Monster.Existence.StdOdd

namespace CFSG
open Subgroup
variable {G : Type*} [Group G] {M : Subgroup G}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
public theorem map_conj_eq_self_of_mem_k {g : G} (hg : g ∈ M) : M.map (MulAut.conj g) = M :=
  Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hg)

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] {V : Subgroup G} [V.Normal]

public theorem mem_normalizer_of_normal (g : G) : g ∈ Subgroup.normalizer (V : Set G) := by
  rw [Subgroup.normalizer_eq_top]
  exact Subgroup.mem_top g

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {L : Type*} [Group L]

public theorem le_normalizer_of_normal (A : Subgroup L) (N : Subgroup L) [N.Normal] :
    A ≤ normalizer (N : Set L) := by rw [Subgroup.normalizer_eq_top]; exact le_top

end CFSG.FeitThompson
