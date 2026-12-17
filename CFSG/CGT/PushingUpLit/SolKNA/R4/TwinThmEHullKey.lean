module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmEWRestrict
public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmEPf8Core
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Shared.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDiscPf5Core

public section

set_option linter.unusedSectionVars false

namespace CFSG.CGT.PushingUpLit.SolKNA.R4

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected
open CFSG.ClassicalInvolution.Disconnected.AschTight CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.Q3NL CFSG.ClassicalInvolution.Q3.PhilipHall.QuaternionBridge
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDisc
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmEW CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmE
open scoped commutatorElement

namespace ThmE

section HullKey


variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {w : G}

theorem hullpf_key (hΩ : HypOmegaGen Ω) (hc2 : IsPGroup 2 (Subgroup.zpowers w))
    {S' : Sylow 2 G} {W' : Subgroup G} (hW' : W' ∈ WSet Ω) (hW'S : W' ≤ (S' : Subgroup G))
    (hwS : w ∈ (S' : Subgroup G)) {S₁ : Sylow 2 ↥(coreHull Ω w)}
    (hS₁ : (S₁ : Subgroup ↥(coreHull Ω w)).map (secEmb Ω w) ≤ (S' : Subgroup G))
    {J : Subgroup G} (hJ : J ∈ tqMembers3 Ω w) {V : Subgroup ↥(coreHull Ω w)}
    (hV : V ∈ USet (hullFam Ω w)) (hVS₁ : V ≤ (S₁ : Subgroup ↥(coreHull Ω w)))
    (hVJ : V ≤ secOf Ω w J) :
    J ⊓ W' ∈ USet Ω ∧ J ⊓ W' ≤ TwinADescent.coreAt w J ∧
      ((J ⊓ W').subgroupOf (Subgroup.centralizer ({w} : Set G))).subgroupOf (coreHull Ω w) ∈
        USet (hullFam Ω w) := by
  have hVU : V.map (secEmb Ω w) ∈ USet Ω := hullpf_map_mem_USet hc2 hV
  have hVmapJ : V.map (secEmb Ω w) ≤ TwinADescent.coreAt w J := hullpf_map_le hJ hVJ
  have hVS' : V.map (secEmb Ω w) ≤ (S' : Subgroup G) := (Subgroup.map_mono hVS₁).trans hS₁
  obtain ⟨-, -, -, -, -, -, -, -, h4⟩ := Sec6Gen.exists_data_of_mem_USet hΩ hVU
  have hcard : 2 < Nat.card ↥(J ⊓ (S' : Subgroup G)) := by
    have := Subgroup.card_le_of_le (le_inf (hVmapJ.trans (TwinADescent.coreAt_le_left w J)) hVS')
    omega
  have hUinf : J ⊓ W' ∈ USet Ω := inf_W_mem_USet_of_card hΩ hW' hW'S hJ.1 hcard
  have hUcore : J ⊓ (S' : Subgroup G) ≤ TwinADescent.coreAt w J :=
    hullpf_inf_le_coreAt hJ.2 hwS
  have hUle : J ⊓ W' ≤ TwinADescent.coreAt w J := (inf_le_inf_left J hW'S).trans hUcore
  obtain ⟨R', -, J', hJ'Ω, hR'J', hUR', hUcyc, hR'card, hU4⟩ :=
    Sec6Gen.exists_data_of_mem_USet hΩ hUinf
  have hU2 : IsPGroup 2 ↥(J ⊓ W') := Sec6Gen.isPGroup_of_mem_USet hΩ hUinf
  have hJJ' : J' = J :=
    Sec6Gen.eq_of_le_of_le hΩ hJ'Ω hJ.1 hU2 hU4 (hUR'.trans hR'J'.1) inf_le_left
  have hR'J : IsSylow2In R' J := hJJ' ▸ hR'J'
  obtain ⟨P, hP, hUP⟩ := IsSylow2In.exists_ge hU2 hUle
  have hPJ : IsSylow2In P J := ((TwinADescent.isSylow2In_coreAt_iff hc2 hJ.2).mp hP).1
  have hPcard : Nat.card ↥P = 2 * Nat.card ↥(J ⊓ W') := by
    rw [hPJ.natCard_eq hR'J, hR'card]
  have hidx : (J ⊓ W').relIndex P = 2 :=
    relIndex_eq_two_of_card hUP hPcard
  exact ⟨hUinf, hUle, hullpf_mem_USet_hullFam hΩ hc2 hJ hP hUP hUcyc hidx⟩

end HullKey

end ThmE

end CFSG.CGT.PushingUpLit.SolKNA.R4
