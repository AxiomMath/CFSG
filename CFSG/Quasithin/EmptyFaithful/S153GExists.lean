module

public import CFSG.Quasithin.EmptyFaithful.S153GJS0
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits
open scoped commutatorElement

section Tools

variable {G : Type} [Group G]

end Tools

theorem countExists_of_ctx : CountExists := by
  intro G _ _ T Mc M V₁ V₂ Yp I L t c cc
  have c25 : Ctx15325L T Mc M V₁ V₂ Yp I L t :=
    c.toCtx15331.toCtx15330.toCtx15328.toCtx15327.toCtx15325L
  have hsyl : IsSylowTwoOf (Sgp153 T V₁) I := c25.facts.toFacts153.sylow
  have hLJ : L ≤ thompsonJ I := le_of_mem_cComp c25.conc.1
  have hIL : I ≤ Subgroup.normalizer (L : Set G) := c.c27.normal
  have hIUI : I ≤ Subgroup.normalizer (UI153 T I : Set G) := le_normalizer_conjClosure _ I
  have hIU : I ≤ Subgroup.normalizer (UL153 T I L : Set G) := fun g hg =>
    cf_mem_normalizer_commutator (hIUI hg) (hIL hg)
  suffices h : ∃ A₀ : Subgroup G, IsMaxElemAbelian (Sgp153 T V₁) A₀ ∧
      ¬ A₀ ≤ Subgroup.centralizer (UL153 T I L : Set G) by
    obtain ⟨A₀, hA₀, hnc⟩ := h
    obtain ⟨B, hB, -⟩ := js0_exists_offender hA₀ hnc
    exact ⟨B, hB⟩
  by_contra hcon
  push Not at hcon
  have hJS : thompsonJ (Sgp153 T V₁) ≤ Subgroup.centralizer (UL153 T I L : Set G) :=
    iSup₂_le fun A hA => hcon A hA
  have hJI : thompsonJ I ≤ Subgroup.centralizer (UL153 T I L : Set G) :=
    thompsonJ_le_of_normalizer hsyl (B6.le_normalizer_centralizer hIU) hJS
  have hLC : L ≤ Subgroup.centralizer (UL153 T I L : Set G) := hLJ.trans hJI
  have hUL : ⁅UL153 T I L, L⁆ = ⊥ := by
    rw [Subgroup.commutator_comm (UL153 T I L) L]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hLC
  have hU : UL153 T I L = ⊥ := commutator_eq_bot_of_commutator_commutator_eq_bot (perfect_of_mem_cComp c25.conc.1) hUL
  obtain ⟨q, -, -, -, hcard, -⟩ := cc.orthogonal
  rw [hU, Subgroup.card_bot] at hcard
  omega

end CFSG.Quasithin
