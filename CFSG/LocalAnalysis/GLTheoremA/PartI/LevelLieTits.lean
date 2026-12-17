module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLie
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SRTTits
import CFSG.LocalAnalysis.GLTheoremA.CatC.ChevQ
import CFSG.RankThree.PartOne.CTP.SeitzExcModels
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp (isSolvable_fixSubgroup_tits)
open CFSG.Sporadic.Schreier.Tits (titsModelEquiv card_titsD)

private theorem lieRowTits_no_glaPComponent {p : ℕ} (hp : p.Prime) {S : Type} [Group S] [Finite S]
    {C I : Subgroup S} (hC : Group.IsSolvable ↥C) (hI : GLAPComponent p C I) : False := by
  have hq : CFSG.Open.IsQuasisimple (↥I ⧸ GLAPPrimeCore p ↥I) :=
    HardMathSupport.Solomon.LocalBalance.isQuasisimple_quot_of_component hp hI
  have : Group.IsSolvable ↥I :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hI.1)
      (Subgroup.inclusion_injective hI.1)
  have : Group.IsSolvable (↥I ⧸ GLAPPrimeCore p ↥I) :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective (GLAPPrimeCore p ↥I))
  exact HardMathSupport.Solomon.Coordinator.false_of_quasisimple_of_solvable hq inferInstance

theorem lieRowTits_downLe_two_of_solvable {p : ℕ} (hp : p.Prime) {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ∃ a b : S, a * b ≠ b * a) (hk : catalogIs S (k2 p))
    (hsol : ∀ β : MulAut S, β ^ p = 1 → β ≠ 1 → Group.IsSolvable ↥(fixSubgroup β)) :
    DownLe p 2 S := by
  intro β hβ I hI
  by_cases h1 : β = 1
  · subst h1
    rw [rtd_fixSubgroup_one] at hI
    obtain ⟨f⟩ := rtd_nonempty_pSimple_equiv_top hp hnc hI
    rw [kLevel_congr p f]
    exact i1412L_kLevel_le_two hk
  · exact (lieRowTits_no_glaPComponent hp (hsol β hβ h1) hI).elim

section TitsRows

private theorem lieRowTits_card (hv : (TauCeti.LieTypeIndex.tits).Valid) {S : Type} [Group S]
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group)) :
    Nat.card S = 17971200 := by
  obtain ⟨e⟩ := titsModelEquiv S 2 1
    (CFSG.RankThree.PartOne.CTP.reeTitsModel_tits (S := S) ⟨hv, he⟩)
  rw [Nat.card_congr e.toEquiv, card_titsD]

theorem kdLieRowTitsThree_holds : KDLieRowTitsThree := by
  unfold KDLieRowTitsThree
  intro hv
  obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.lie_finite_simple ⟨.tits, hv⟩
  have : Finite (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group := hfin
  have : IsSimpleGroup (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group := hsimp
  have hcard : Nat.card (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group = 17971200 :=
    lieRowTits_card hv ⟨MulEquiv.refl _⟩
  have hnc : ∃ a b : (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group, a * b ≠ b * a :=
    exists_noncomm_of_simple_not_prime (by rw [hcard]; norm_num)
  have hk : catalogIs (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group (k2 3) :=
    ⟨TauCeti.CFSGIndex.lie ⟨.tits, hv⟩, by simp [k2, k2Lie], ⟨MulEquiv.refl _⟩⟩
  refine lieRowTits_downLe_two_of_solvable (p := 3) Nat.prime_three hnc hk ?_
  intro β hβ hβ1
  exact isSolvable_fixSubgroup_tits hv hnc ⟨MulEquiv.refl _⟩ Nat.prime_three (by norm_num)
    hβ hβ1

theorem kdLieRowTitsFive_holds : KDLieRowTitsFive := by
  unfold KDLieRowTitsFive
  intro hv
  obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.lie_finite_simple ⟨.tits, hv⟩
  have : Finite (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group := hfin
  have : IsSimpleGroup (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group := hsimp
  have hcard : Nat.card (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group = 17971200 :=
    lieRowTits_card hv ⟨MulEquiv.refl _⟩
  have hnc : ∃ a b : (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group, a * b ≠ b * a :=
    exists_noncomm_of_simple_not_prime (by rw [hcard]; norm_num)
  have hk : catalogIs (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group (k2 5) :=
    ⟨TauCeti.CFSGIndex.lie ⟨.tits, hv⟩, by simp [k2, k2Lie], ⟨MulEquiv.refl _⟩⟩
  refine lieRowTits_downLe_two_of_solvable (p := 5) (by norm_num) hnc hk ?_
  intro β hβ hβ1
  exact isSolvable_fixSubgroup_tits hv hnc ⟨MulEquiv.refl _⟩ (by norm_num) (by norm_num)
    hβ hβ1

end TitsRows

end CFSG.LocalAnalysis.GLTheoremA
