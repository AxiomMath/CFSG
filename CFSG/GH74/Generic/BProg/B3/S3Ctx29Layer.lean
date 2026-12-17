module

public import CFSG.GH74.Generic.BProg.B3.S3Ctx29Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.Generic.BProg.B3

open CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.GH74.Generic.BProg CFSG.Blueprint
  CFSG.Assembly.LowTwoRank CFSG.LocalCores CFSG.ClassicalInvolution.Balance Subgroup
  CFSG.ABGLocalTools
open scoped commutatorElement

namespace S3Ctx29Layer

variable {G : Type} [Group G] [Finite G]

theorem pLayerOf_map_conj_le_of_mem_normalizer {X : Subgroup G} {g : G}
    (hg : g ∈ normalizer (X : Set G)) :
    (pLayerOf 2 X).map (MulAut.conj g).toMonoidHom ≤ pLayerOf 2 X := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun K hK => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have hX : X.map (MulAut.conj g).toMonoidHom = X := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  have h := Stage1.Thm2.Recip.isPCompIn_map_conj hK g
  rw [hX] at h
  exact le_sSup h

omit [Finite G] in
theorem pLayerOf_le {X : Subgroup G} : pLayerOf 2 X ≤ X := sSup_le fun _ hL => hL.1

theorem mem_cSec_pLayerOf {K : Subgroup G} {y g : G} (hg : g ∈ cSec K) (hgy : g * y = y * g) :
    g ∈ cSec (pLayerOf 2 (K ⊓ centralizer ({y} : Set G))) := by
  have hgK : g ∈ normalizer (K : Set G) := hg.1
  have hgX := fiveCyc_mem_normalizer_inf hgK hgy
  have hgL := mem_normalizer_pLayerOf_of_mem_normalizer hgX
  have hLK : pLayerOf 2 (K ⊓ centralizer ({y} : Set G)) ≤ K :=
    pLayerOf_le.trans inf_le_left
  refine ⟨hgL, TwoThin.mem_normalizer_pPrimeCoreOf hgL, fun l hl => ?_⟩
  refine OddStandard.Solomon75.inf_pPrimeCoreOf_le_pPrimeCoreOf hLK (Subgroup.mem_inf.2 ⟨?_, hg.2.2 l (hLK hl)⟩)
  have h1 : g * l⁻¹ * g⁻¹ ∈ pLayerOf 2 (K ⊓ centralizer ({y} : Set G)) :=
    (mem_normalizer_iff.mp hgL _).mp (inv_mem hl)
  have h2 : ⁅l, g⁆ = l * (g * l⁻¹ * g⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [h2]
  exact mul_mem hl h1

end S3Ctx29Layer

end CFSG.GH74.Generic.BProg.B3
