module

public import CFSG.GH74.GLS.IVK.Proofs2.Ivk93Cfg
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.GLS.IVK.Proofs2

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.IVK CFSG.Blueprint
open scoped commutatorElement

theorem ivk93x_eq_centralizer_of_pComp {J : Type} [Group J] {x : J} {L : Subgroup J}
    (hL : IsPCompIn 2 (centralizer ({x} : Set J)) L) (hns : ¬ Group.IsSolvable ↥L)
    (hq : CFSG.IsQuasisimple ↥(centralizer ({x} : Set J))) : L = centralizer ({x} : Set J) := by
  obtain ⟨hle, hcomp⟩ := hL
  obtain ⟨-, -, hs, -, -⟩ := id hcomp
  rcases OddStandard.SmallF3.Omega.subnormal_le_center_or_eq_top_of_isQuasisimple' hq hs with hc | htop
  · exfalso
    apply hns
    refine Group.isSolvable_of_comm (fun a b => ?_)
    have ha : (⟨(a : J), hle a.2⟩ : ↥(centralizer ({x} : Set J))) ∈
        Subgroup.center ↥(centralizer ({x} : Set J)) := hc (Subgroup.mem_subgroupOf.mpr a.2)
    exact Subtype.ext (congrArg Subtype.val ((Subgroup.mem_center_iff.mp ha) ⟨(b : J), hle b.2⟩)).symm
  · exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)

namespace Ivk93Cfg

variable {J : Type} [Group J] [Finite J] {x : J} {q : ℕ} {L₁ L₂ : Subgroup J}

theorem false_of_quasisimple_centralizer (h : Ivk93Cfg x q L₁ L₂)
    (hq : CFSG.IsQuasisimple ↥(centralizer ({x} : Set J))) : False :=
  h.ne ((ivk93x_eq_centralizer_of_pComp h.comp₁ h.not_solvable₁ hq).trans
    (ivk93x_eq_centralizer_of_pComp h.comp₂ h.symm.not_solvable₁ hq).symm)

end Ivk93Cfg

end CFSG.GH74.GLS.IVK.Proofs2
