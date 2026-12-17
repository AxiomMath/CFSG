module

public import CFSG.Open.GLADefs
import CFSG.HardMathSupport.Solomon.LocalBalance.Components
import CFSG.Mathlib.GroupTheory.Solvable

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement

public theorem l514y0_glaPComponent_self {Y : Type*} [Group Y] [Finite Y] {S : Subgroup Y}
    (hq : CFSG.Open.IsQuasisimple ↥S) (h3 : 3 ∣ Nat.card S) : GLAPComponent 3 S S := by
  set O : Subgroup ↥S := GLAPPrimeCore 3 ↥S with hO
  have hOtop : O ≠ ⊤ := by
    intro h
    have hc := coprime_card_gLAPPrimeCore_aux 3 ↥S
    rw [← hO, h, Subgroup.card_top] at hc
    exact absurd (Nat.eq_one_of_dvd_coprimes hc (dvd_refl 3) h3) (by norm_num)
  have hnt : Nontrivial (↥S ⧸ O) := by
    rw [QuotientGroup.nontrivial_iff]
    exact hOtop
  have hqq : CFSG.Open.IsQuasisimple (↥S ⧸ O) :=
    LocalAnalysis.UniquenessCase.UC22.uc22br4_isQuasisimple_of_surjective hq (QuotientGroup.mk' O) (QuotientGroup.mk'_surjective _)
  have hL : (S.subgroupOf S).map (QuotientGroup.mk' O) = ⊤ := by
    rw [Subgroup.subgroupOf_self, Subgroup.map_top, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  refine ⟨le_rfl, IsSubnormal.refl S, ⟨le_top, ?_, ?_⟩, ?_⟩
  · rw [hL]; exact IsSubnormal.refl _
  · rw [hL]
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv
      Subgroup.topEquiv.symm hqq
  · intro J hJ _ heq
    rw [hL] at heq
    have hsup : J.subgroupOf S ⊔ O = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' O) (J.subgroupOf S)
      rw [heq, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have : O.Normal := GLAPPrimeCore.normal 3 ↥S
    have hOZ : O ≤ Subgroup.center ↥S := by
      rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hq O with h | h
      · exact h
      · exact absurd h hOtop
    have hsup' : J.subgroupOf S ⊔ Subgroup.center ↥S = ⊤ :=
      top_le_iff.1 (hsup ▸ sup_le_sup_left hOZ _)
    have htop := eq_top_of_sup_center hq.1 hsup'
    exact absurd (Subgroup.subgroupOf_eq_top.1 htop) (not_le_of_gt hJ)

end CFSG.HardMathSupport.Solomon.Coordinator
