module

public import CFSG.RankThree.PartTwo.Sec4.Item47Inputs
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Interface
import CFSG.Shared.HardMathSupport.Solomon.LocalBalance.Components

public section

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L

open CFSG.HardMathSupport.Solomon.Coordinator.LieComp CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.LocalAnalysis.GLTheoremB CFSG.RankThree.LocalRank
open CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512Ns (isQuasisimple_barX_iff barX_eq_iff_cov
  glaPComponent_up barX_isSubnormal_top)

open scoped commutatorElement

section Comp

variable {G : Type*} [Group G] [Finite G]

theorem glaPComponent_three_of_isComponentOf {X J : Subgroup G}
    (hJ : CFSG.Open.IsComponentOf J X) (h3 : 3 ∣ Nat.card J) : CFSG.Open.GLAPComponent 3 X J :=
  glaPComponent_up Nat.prime_three (HardMathSupport.Solomon.Coordinator.l514y0_glaPComponent_self hJ.2.2 h3) hJ.1 hJ.2.1

end Comp

section Theta

variable {Q : Type*} [Group Q] [Finite Q]

theorem theta_eq_glaPPrimeCore (hQ : CFSG.Open.IsQuasisimple Q) (h3 : 3 ∣ Nat.card Q) :
    aschbacherSolvableCore 3 Q = CFSG.Open.GLAPPrimeCore 3 Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨-, hchar, h3θ, hmax, -⟩ := solvable_prime_complement_core_characterization
    (H := Q) Nat.prime_three
  apply le_antisymm
  · have := hchar
    have hn : (aschbacherSolvableCore 3 Q).Normal := inferInstance
    have hc : Nat.Coprime 3 (Nat.card (aschbacherSolvableCore 3 Q)) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3θ
    exact le_sSup ⟨hn, hc⟩
  · have hO := HardMathSupport.Solomon.Coordinator.i253_primeCore_le_center hQ h3
    have hsol : Group.IsSolvable (CFSG.Open.GLAPPrimeCore 3 Q) :=
      Group.isSolvable_of_comm fun a b => by
        apply Subtype.ext
        show (a : Q) * b = b * a
        exact Subgroup.mem_center_iff.1 (hO b.2) (a : Q)
    have h3O : ¬ 3 ∣ Nat.card (CFSG.Open.GLAPPrimeCore 3 Q) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 CFSG.pPrimeCore_coprime_card
    exact hmax _ inferInstance hsol h3O

noncomputable def thetaQuotEquivBarOf {G : Type*} [Group G] {J : Subgroup G} [Finite J]
    (hJ : CFSG.Open.IsQuasisimple ↥J) (h3 : 3 ∣ Nat.card J) :
    (↥J ⧸ aschbacherSolvableCore 3 ↥J) ≃* barOf 3 J :=
  QuotientGroup.quotientMulEquivOfEq (theta_eq_glaPPrimeCore hJ h3)

end Theta

section TripleCover

theorem three_dvd_card_of_isTripleCover {X Y : Type*} [Group X] [Group Y] [Finite X]
    (h : Sec4.IsTripleCover X Y) : 3 ∣ Nat.card X := by
  have := Subgroup.card_subgroup_dvd_card (Subgroup.center X)
  rw [h.1] at this
  exact this

theorem three_dvd_card_of_isTripleCover_theta {G : Type*} [Group G] {J : Subgroup G} [Finite J]
    {Y : Type*} [Group Y] (h : Sec4.IsTripleCover (↥J ⧸ aschbacherSolvableCore 3 ↥J) Y) :
    3 ∣ Nat.card J :=
  (three_dvd_card_of_isTripleCover h).trans
    (Subgroup.card_quotient_dvd_card (aschbacherSolvableCore 3 ↥J))

theorem not_isTripleCover_of_lieCompData {G : Type} [Group G] {J : Subgroup G} [Finite J]
    {q : ℕ} (hJ : CFSG.Open.IsQuasisimple ↥J) (hd : LieCompData q (barOf 3 J))
    (h6 : Sec4.IsTripleCover (↥J ⧸ aschbacherSolvableCore 3 ↥J) (alternatingGroup (Fin 6))) :
    False := by
  have h3 := three_dvd_card_of_isTripleCover_theta h6
  have h6' := KFacts.KS14.isTripleCover_congr (thetaQuotEquivBarOf hJ h3) h6
  exact hd.centre h6'.2 (by rw [h6'.1])

end TripleCover

section At

variable {S : Type} [Group S] [Finite S]

omit [Finite S] in
theorem autFix_eq_fixSub (β : MulAut S) : Sec4.autFix β = Lemma510Ns.fixSub β :=
  Subgroup.ext fun _ => Iff.rfl

@[expose] def NoA6At (β : MulAut S) : Prop :=
  ∀ J : Subgroup S, J ≤ Sec4.autFix β → CFSG.IsQuasisimple ↥J →
    (J.subgroupOf (Sec4.autFix β)).IsSubnormal →
    ¬ Sec4.IsTripleCover (↥J ⧸ aschbacherSolvableCore 3 ↥J) (alternatingGroup (Fin 6))

theorem glaPComponent_of_autFix {β : MulAut S} {J : Subgroup S} (hJ : J ≤ Sec4.autFix β)
    (hq : CFSG.IsQuasisimple ↥J) (hsn : (J.subgroupOf (Sec4.autFix β)).IsSubnormal)
    (h3 : 3 ∣ Nat.card J) : CFSG.Open.GLAPComponent 3 (Lemma510Ns.fixSub β) J := by
  have hJo : CFSG.Open.IsQuasisimple ↥J :=
    (CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_open _).1
      ((CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_native _).2 hq)
  rw [autFix_eq_fixSub] at hJ hsn
  exact glaPComponent_three_of_isComponentOf ⟨hJ, AGLEmbeddingD2.Tits.GN516.isSubnormal_of_mathlib hJ hsn, hJo⟩ h3

theorem noA6At_of_data {β : MulAut S} {q : ℕ}
    (h : ∀ J : Subgroup S, CFSG.Open.GLAPComponent 3 (Lemma510Ns.fixSub β) J →
      LieCompData q (barOf 3 J)) : NoA6At β := by
  intro J hJ hq hsn h6
  have hJo : CFSG.Open.IsQuasisimple ↥J :=
    (CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_open _).1
      ((CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_native _).2 hq)
  exact not_isTripleCover_of_lieCompData hJo
    (h J (glaPComponent_of_autFix hJ hq hsn (three_dvd_card_of_isTripleCover_theta h6))) h6

end At

end CFSG.RankThree.PartTwo.Sec4.Ronan148L
