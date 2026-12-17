module

public import CFSG.Quasithin.Vol2.GoldschmidtF431D4AutPt
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.EmptyFaithful.S1421Inputs
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Shared.Mathlib.Algebra.Group.End

public section

namespace CFSG.Quasithin.D4Hex

open CFSG.LargeExtraspecial.S63 CFSG.Quasithin

@[expose] noncomputable def d3T : Subgroup (MulAut D) := d4U.map (MulAut.conj : D →* MulAut D)

@[expose] noncomputable def d3z : MulAut D := MulAut.conj d4z

@[expose] noncomputable def d3t : MulAut D := MulAut.conj d4t

theorem mem_centralizer_conj_iff {G : Type*} [Group G]
    (hinj : Function.Injective (MulAut.conj : G →* MulAut G)) (α : MulAut G) (g : G) :
    α ∈ Subgroup.centralizer ({MulAut.conj g} : Set (MulAut G)) ↔ α g = g := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h1 : α * MulAut.conj g * α⁻¹ = MulAut.conj g := by rw [h]; group
    rw [Fischer.mul_conj_mul_inv] at h1
    exact hinj h1
  · intro h
    have h1 := Fischer.mul_conj_mul_inv α g
    rw [h] at h1
    calc α * MulAut.conj g = (α * MulAut.conj g * α⁻¹) * α := by group
      _ = MulAut.conj g * α := by rw [h1]

theorem orderOf_conj {G : Type*} [Group G]
    (hinj : Function.Injective (MulAut.conj : G →* MulAut G)) (g : G) :
    orderOf (MulAut.conj g) = orderOf g :=
  orderOf_injective _ hinj g

section Model

theorem conj_injective (hs : IsSimpleGroup D) :
    Function.Injective (MulAut.conj : D →* MulAut D) := by
  intro g g' h
  apply act_injective hs
  rw [← autPt_conj, ← autPt_conj, h]

end Model

theorem mem_d3T_iff {α : MulAut D} : α ∈ d3T ↔ ∃ u ∈ d4U, MulAut.conj u = α := Subgroup.mem_map

theorem conj_mem_d3T {u : D} (hu : u ∈ d4U) : MulAut.conj u ∈ d3T :=
  Subgroup.mem_map_of_mem _ hu

theorem d3z_mem_d3T : d3z ∈ d3T := conj_mem_d3T d4z_mem_d4U

theorem d3t_mem_d3T : d3t ∈ d3T := conj_mem_d3T d4t_mem_d4U

end CFSG.Quasithin.D4Hex
