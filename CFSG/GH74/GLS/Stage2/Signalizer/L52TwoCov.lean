module

public import CFSG.GH74.GLS.Stage2.Signalizer.Defs
public import CFSG.GH74.GLS.Stage1.Thm2.Recip.Gen2
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.L52Two

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.Stage1.Thm2.Recip
open scoped commutatorElement

section NoFin

variable {G : Type} [Group G]

end NoFin

section Fin

variable {G : Type} [Group G] [Finite G]

theorem le_normalizer_pLayerOf (X : Subgroup G) :
    X ≤ normalizer ((pLayerOf 2 X : Subgroup G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro z
  constructor
  · intro hz
    have h1 : (MulAut.conj g).toMonoidHom z ∈ (pLayerOf 2 X).map (MulAut.conj g).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hz
    simpa [MulAut.conj_apply] using pLayerOf_map_conj_le hg h1
  · intro hz
    have h1 : (MulAut.conj g⁻¹).toMonoidHom (g * z * g⁻¹) ∈
        (pLayerOf 2 X).map (MulAut.conj g⁻¹).toMonoidHom := Subgroup.mem_map_of_mem _ hz
    have h2 := pLayerOf_map_conj_le (Subgroup.inv_mem _ hg) h1
    simpa [MulAut.conj_apply, mul_assoc] using h2

theorem covering_of_normalizes {L₀ T Tstar A : Subgroup G} (hTstar : Tstar = L₀ ⊔ T)
    (hT2 : IsPGroup 2 ↥T) (hTN : T ≤ normalizer (L₀ : Set G))
    (hcov : Covers A Tstar (pPrimeCoreOf 2 Tstar)) :
    L₀ ≤ (A ⊓ L₀) ⊔ pPrimeCoreOf 2 L₀ := by
  have hL₀T : L₀ ≤ Tstar := hTstar ▸ le_sup_left
  have hTstarN : Tstar ≤ normalizer (L₀ : Set G) :=
    hTstar ▸ sup_le Subgroup.le_normalizer hTN
  have hOodd : Odd (Nat.card ↥(pPrimeCoreOf 2 Tstar)) := odd_card_O Tstar
  have hOL₀ : pPrimeCoreOf 2 Tstar ≤ L₀ := by
    intro o ho
    have hoT : o ∈ L₀ ⊔ T := hTstar ▸ Bender.Thm2.L128.pPrimeCoreOf_le Tstar ho
    obtain ⟨k, hk⟩ := exists_two_pow_mem_of_mem_sup hT2 hTN hoT
    have hodd : Odd (orderOf o) :=
      Odd.of_dvd_nat hOodd (Subgroup.orderOf_dvd_natCard _ ho)
    exact mem_of_odd_of_two_pow_mem hodd hk
  have hOpL₀ : pPrimeCoreOf 2 Tstar ≤ pPrimeCoreOf 2 L₀ :=
    LU.Local.le_pPrimeCoreOf_odd hOL₀
      (hL₀T.trans (Generic.BProg.B2.SD.TwoA7Geo.le_normalizer_pPrimeCoreOf' Tstar)) (Nat.coprime_two_left.2 hOodd)
  intro l hl
  have hl' : l ∈ (A ⊓ Tstar) ⊔ pPrimeCoreOf 2 Tstar := hcov (hL₀T hl)
  have hAN : A ⊓ Tstar ≤ normalizer ((pPrimeCoreOf 2 Tstar : Subgroup G) : Set G) :=
    fun a ha => Generic.BProg.B2.SD.TwoA7Geo.le_normalizer_pPrimeCoreOf' Tstar ha.2
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hAN] at hl'
  obtain ⟨a, ha, o, ho, rfl⟩ := hl'
  have haL : a ∈ L₀ := by
    have : a = (a * o) * o⁻¹ := by group
    rw [this]
    exact L₀.mul_mem hl (L₀.inv_mem (hOL₀ ho))
  exact Subgroup.mul_mem_sup (Subgroup.mem_inf.2 ⟨ha.1, haL⟩) (hOpL₀ ho)

theorem covering_L0 {U T Tstar H P : Subgroup G}
    (hTstar : Tstar = pLayerOf 2 (centralizer (U : Set G)) ⊔ T)
    (hT2 : IsPGroup 2 ↥T) (hTC : T ≤ centralizer (U : Set G))
    (hcov : Covers (H ⊓ normalizer (P : Set G)) Tstar (pPrimeCoreOf 2 Tstar)) :
    pLayerOf 2 (centralizer (U : Set G)) ≤
      (H ⊓ pLayerOf 2 (centralizer (U : Set G))) ⊔
        pPrimeCoreOf 2 (pLayerOf 2 (centralizer (U : Set G))) :=
  (covering_of_normalizes hTstar hT2 (hTC.trans (le_normalizer_pLayerOf _)) hcov).trans
    (sup_le_sup_right (inf_le_inf_right _ inf_le_left) _)

end Fin

end CFSG.GH74.GLS.Stage2.Signalizer.L52Two
