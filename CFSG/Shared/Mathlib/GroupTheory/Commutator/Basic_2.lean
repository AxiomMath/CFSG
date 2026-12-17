module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG
open scoped commutatorElement
variable {E : Type*} [Group E]

public theorem central_of_class (hclass : commutator E ≤ Subgroup.center E) :
    ∀ x y : E, ⁅x, y⁆ ∈ Subgroup.center E := fun x y =>
  hclass (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremA.H301
open scoped commutatorElement
variable {E : Type*} [Group E]

public theorem commutatorElement_mul_left_of_central {x y w : E}
    (h : ⁅y, w⁆ ∈ Subgroup.center E) : ⁅x * y, w⁆ = ⁅y, w⁆ * ⁅x, w⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.1 h x, mul_inv_cancel_right]

end CFSG.LocalAnalysis.GLTheoremA.H301

namespace CFSG.Quasithin.H13.Ch4.E443.F4411
open Subgroup
variable {G : Type*} [Group G]

public theorem commutator_eq_top_of_perfect {Y : Subgroup G} (hY : ⁅Y, Y⁆ = Y) :
    commutator Y = ⊤ := by
  apply Subgroup.map_injective Y.subtype_injective
  rw [Subgroup.map_subtype_commutator, hY, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end CFSG.Quasithin.H13.Ch4.E443.F4411

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G] {L : Subgroup G} {P : Subgroup G}

public theorem commutator_subgroupOf_eq (hP : P ≤ L) :
    ⁅P.subgroupOf L, P.subgroupOf L⁆ = (⁅P, P⁆ : Subgroup G).subgroupOf L := by
  have hinj : Function.Injective (Subgroup.map L.subtype) :=
    Subgroup.map_injective L.subtype_injective
  apply hinj
  rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.2 hP, inf_eq_left.2 ((Subgroup.commutator_le_self P).trans hP)]

end CFSG.FeitThompson

namespace CFSG.StandardType.A8LiftHom
open scoped commutatorElement
variable {S : Type*} [Group S]

public lemma commutatorElement_mul_central_left {z a b : S} (hz : z ∈ Subgroup.center S) :
    ⁅a * z, b⁆ = ⁅a, b⁆ := by
  have h : ⁅z, b⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz b).symm
  rw [commutatorElement_mul_left_eq_conj_mul, h]
  simp

end CFSG.StandardType.A8LiftHom

namespace CFSG.StandardType.A8LiftHom
open scoped commutatorElement
variable {S : Type*} [Group S]

public lemma commutatorElement_mul_central_right {z a b : S} (hz : z ∈ Subgroup.center S) :
    ⁅a, b * z⁆ = ⁅a, b⁆ := by
  have h : ⁅a, z⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz a)
  rw [commutatorElement_mul_right_eq_mul_conj, h]
  simp

end CFSG.StandardType.A8LiftHom

namespace CFSG.FeitThompson
open Subgroup
open scoped commutatorElement
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {E : Type*} [Group E] {Q : Subgroup E}

public theorem normal_commutator_top_left (Q : Subgroup E) : (⁅(⊤ : Subgroup E), Q⁆).Normal := by
  have h := Subgroup.normal_subgroupOf_commutator_sup (⊤ : Subgroup E) Q
  rw [top_sup_eq] at h
  have h2 := h.map (⊤ : Subgroup E).subtype
    (by rw [← MonoidHom.range_eq_top, Subgroup.range_subtype])
  rwa [Subgroup.subgroupOf_map_subtype, inf_top_eq] at h2

end CFSG.FeitThompson

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

public theorem commutator_eq_top_of_simple {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) : commutator S = ⊤ := by
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left fun h =>
    hS ((_root_.commutator_eq_bot_iff (G := S)).mp h)

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
