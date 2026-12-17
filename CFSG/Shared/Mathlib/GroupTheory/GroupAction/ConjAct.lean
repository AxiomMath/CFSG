module

public import Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct

namespace CFSG.Sporadic.Recognition.JankoWong
open Subgroup
open scoped commutatorElement
variable {E : Type*} [Group E]

public theorem index_centralizer_eq_ncard (y : E) :
    (centralizer ({y} : Set E)).index = (MulAction.orbit (ConjAct E) y).ncard := by
  rw [centralizer_eq_comap, Subgroup.index_comap_of_surjective _
    (ConjAct.toConjAct : E ≃* ConjAct E).surjective, MulAction.index_stabilizer]

end CFSG.Sporadic.Recognition.JankoWong

namespace CFSG.RankThree.PartTwo.Sec10.Sec10XSteps
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem centralizer_le_normalizer_zpowers [Finite G] (c : G) :
    Subgroup.centralizer ({c} : Set G) ≤ Subgroup.normalizer (Subgroup.zpowers c : Set G) :=
  fun g hg => mem_normalizer_zpowers (by
    rw [Subgroup.mem_centralizer_singleton_iff.mp hg, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers c)

end CFSG.RankThree.PartTwo.Sec10.Sec10XSteps
