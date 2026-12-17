module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Blueprint.Chevalley
public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec63P_conj_mem_conjugate {J : Subgroup G} {u a : G} (hu : orderOf u = 2) (ha : a ∈ J) :
    u * a * u⁻¹ ∈ CFSG.conjugate J u := by
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  have h : u * (u * a * u⁻¹) * u⁻¹ = a := by
    calc u * (u * a * u⁻¹) * u⁻¹ = (u * u) * a * (u * u)⁻¹ := by group
      _ = a := by rw [mul_self_eq_one_of_orderOf_eq_two hu]; group
  rw [h]
  exact ha

end CFSG.OddStandard.SmallF3.Omega
