module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6Helpers
import CFSG.LocalAnalysis.ComponentInitial.OddLinearTwoAliases
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint
open scoped commutatorElement

namespace LayerS6

private theorem isQuasisimple_alt6 : CFSG.IsQuasisimple (alternatingGroup (Fin 6)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  exact LocalAnalysis.RankThreeTheoremC.zja_isQuasisimple_of_simple LocalAnalysis.GLTheoremB.Prop95Iv.alt_six_nonabelian

theorem layer_equiv_alt6 {H : Type*} [Group H] (e : H ≃* Equiv.Perm (Fin 6)) :
    Nonempty (↥(CFSG.layer H) ≃* alternatingGroup (Fin 6)) := by
  let E : Subgroup H := (alternatingGroup (Fin 6)).map e.symm.toMonoidHom
  have : E.Normal := Subgroup.Normal.map inferInstance _ e.symm.surjective
  let eE : ↥E ≃* alternatingGroup (Fin 6) :=
    ((alternatingGroup (Fin 6)).equivMapOfInjective e.symm.toMonoidHom e.symm.injective).symm
  have hmem : ∀ x : H, x ∈ E ↔ e x ∈ alternatingGroup (Fin 6) := by
    intro x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨e x, hx, by simp⟩
  have hsolv : Group.IsSolvable (H ⧸ E) := by
    refine Group.isSolvable_of_comm fun a b => ?_
    induction a using QuotientGroup.induction_on with | _ x => ?_
    induction b using QuotientGroup.induction_on with | _ y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, hmem,
      Equiv.Perm.mem_alternatingGroup]
    simp [mul_comm]
  have hlayer : CFSG.layer H = E :=
    layer_eq_of_normal_quasisimple E (CFSG.IsQuasisimple.of_mulEquiv eE isQuasisimple_alt6) hsolv
  exact ⟨(MulEquiv.subgroupCongr hlayer).trans eE⟩

variable {G : Type} [Group G] {L : Subgroup G} {s : G}

theorem layerCent_equiv_alt6 (e : ↥(L ⊓ centralizer ({s} : Set G)) ≃* Equiv.Perm (Fin 6)) :
    Nonempty (↥(layerCent L s) ≃* alternatingGroup (Fin 6)) := by
  obtain ⟨e'⟩ := layer_equiv_alt6 e
  exact ⟨(((CFSG.layer ↥(L ⊓ centralizer ({s} : Set G))).equivMapOfInjective
    (L ⊓ centralizer ({s} : Set G)).subtype (Subgroup.subtype_injective _)).symm).trans e'⟩

theorem layerCent_ne_bot_of_equiv (e : ↥(L ⊓ centralizer ({s} : Set G)) ≃* Equiv.Perm (Fin 6)) :
    layerCent L s ≠ ⊥ := by
  obtain ⟨e1⟩ := layerCent_equiv_alt6 e
  intro hbot
  have hcard := Nat.card_congr e1.toEquiv
  rw [hbot, Subgroup.card_bot, ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six] at hcard
  omega

theorem isL29_layerCent_of_equiv (e : ↥(L ⊓ centralizer ({s} : Set G)) ≃* Equiv.Perm (Fin 6)) :
    IsL29 (layerCent L s) := by
  obtain ⟨e1⟩ := layerCent_equiv_alt6 e
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup ↥(layerCent L s) := e1.isSimpleGroup
  have : Finite ↥(layerCent L s) := Finite.of_equiv _ e1.symm.toEquiv
  have hcard : Nat.card ↥(layerCent L s) = 360 := by
    rw [Nat.card_congr e1.toEquiv, ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six]
  have hodd : CFSG.oddCore ↥(layerCent L s) = ⊥ :=
    QuasithinUnique.oddCore_eq_bot_of_isSimpleGroup_of_even (by rw [hcard]; decide)
  have e2 : (↥(layerCent L s) ⧸ CFSG.oddCore ↥(layerCent L s)) ≃* alternatingGroup (Fin 6) :=
    ((QuotientGroup.quotientMulEquivOfEq hodd).trans QuotientGroup.quotientBot).trans e1
  exact Or.inl ⟨by decide,
    CFSG.LocalAnalysis.ComponentInitial.statedClassicalModel_psl_two_nine_of_alternating_six _
      ⟨e2⟩⟩

theorem isComponentIn_layerCent_of_equiv [Finite G]
    (e : ↥(L ⊓ centralizer ({s} : Set G)) ≃* Equiv.Perm (Fin 6)) :
    IsComponentIn (layerCent L s) (L ⊓ centralizer ({s} : Set G)) :=
  isComponentIn_layerCent (Or.inr (Or.inl (isL29_layerCent_of_equiv e)))

end LayerS6

end CFSG.OddStandard.SmallF3.Omega
