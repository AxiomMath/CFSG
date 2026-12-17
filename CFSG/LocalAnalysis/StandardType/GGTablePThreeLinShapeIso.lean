module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeLinDefs
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeRLeaf
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.LinearInner
public import CFSG.CharacterTheory.Wreathed.BrauerWongTypes
public import CFSG.CharacterTheory.Wreathed.WreathCentralSquare
public import CFSG.ClassicalInvolution.Balance.LocalBalance.Faithful
public import CFSG.HardMathSupport.Solomon.Coordinator.B3FamPC
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma28
public import CFSG.HardMathSupport.Solomon.LocalBalance.Sec5Statements
public import CFSG.HardMathSupport.Timmesfeld.Proving.ExistsOrderPCentralizer
public import CFSG.HardMathSupport.Timmesfeld.Proving.GLAPrimeCoreCentralizer
public import CFSG.LocalAnalysis.AGLEmbedding.CaseThreeFamilies
public import CFSG.LocalAnalysis.AGLEmbedding.ResidualTools
public import CFSG.LocalAnalysis.GLTheoremB.Lemma911Defs
public import CFSG.LocalAnalysis.GLTheoremB.SchreierTools
public import CFSG.RankThree.PartOne.KC.LinearCommutantFactors
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.StandardType.TablePThreeKG

open CFSG CFSG.Assembly
open Polynomial CFSG.RankThree.PartOne.KCPrimary CFSG.LocalAnalysis.ComponentInitial
open CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple CFSG.RankThree.CALinearPrimary

section Commutator

open scoped commutatorElement

end Commutator

private theorem nonempty_specialLinear_centerQuot_equiv_projectiveSL
    (m : ℕ) (E : Type) [Field E] :
    Nonempty (Matrix.SpecialLinearGroup (Fin m) E ⧸
      Subgroup.center (Matrix.SpecialLinearGroup (Fin m) E) ≃* LinearFlag.projectiveSL m E) :=
  ⟨QuotientGroup.quotientMulEquivOfEq (LinearFlag.scalars_eq_center (n := m) (K := E)).symm⟩

theorem linShape_iso
    {K : Type} [Field K] [Finite K]
    {N : ℕ}
    {X : Type} [Group X] [Finite X]
    {J : Subgroup X}
    {θ : X ⧸ Subgroup.center X ≃* PSLg N K}
    {J' : Subgroup (PSLg N K)} (hJ' : J' = J.map (proj θ)) (hperfJ : commutator J = ⊤)
    {E : Type} [Field E] {m : ℕ}
    {f : Matrix.SpecialLinearGroup (Fin m) E →* ↥J'}
    (hm : 2 ≤ m) (hmE : m = 2 → 4 ≤ Nat.card E)
    (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center _) :
    Nonempty (J ⧸ Subgroup.center J ≃* PSLg m E) := by
  have : Group.IsPerfect ↥J := Group.IsPerfect.mk hperfJ
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin m) E) :=
    uniNCComp_isPerfectSL m E hm hmE
  have hproj : ∀ x : X, proj θ x = 1 → x ∈ Subgroup.center X := by
    intro x hx
    have h1 : θ (QuotientGroup.mk x : X ⧸ Subgroup.center X) = 1 := hx
    have h2 : (QuotientGroup.mk x : X ⧸ Subgroup.center X) = 1 :=
      θ.injective (by simpa using h1)
    exact (QuotientGroup.eq_one_iff x).mp h2
  let π : ↥J →* ↥J' := ((proj θ).comp J.subtype).codRestrict J' (fun x => by
    change proj θ (x : X) ∈ J'
    rw [hJ']
    exact Subgroup.mem_map_of_mem (proj θ) x.2)
  have hcoe : ∀ x : ↥J, ((π x : ↥J') : PSLg N K) = proj θ (x : X) := fun x => rfl
  have hπsurj : Function.Surjective π := by
    intro y
    have hy : (y : PSLg N K) ∈ J.map (proj θ) := by
      rw [← hJ']; exact y.2
    rw [Subgroup.mem_map] at hy
    obtain ⟨x, hxJ, hxy⟩ := hy
    refine ⟨⟨x, hxJ⟩, ?_⟩
    apply Subtype.ext
    rw [hcoe]
    exact hxy
  have hπker : π.ker ≤ Subgroup.center ↥J := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hxproj : proj θ (x : X) = 1 := by
      rw [← hcoe x, hx]; rfl
    have hxX : (x : X) ∈ Subgroup.center X := hproj x.1 hxproj
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    simpa using (Subgroup.mem_center_iff.mp hxX) (y : X)
  obtain ⟨eJ⟩ := cqEquiv_of_cover π hπsurj hπker
  obtain ⟨eSL⟩ := cqEquiv_of_cover f hf hker
  have e3 : Matrix.SpecialLinearGroup (Fin m) E ⧸
      Subgroup.center (Matrix.SpecialLinearGroup (Fin m) E) ≃* PSLg m E :=
    (nonempty_specialLinear_centerQuot_equiv_projectiveSL m E).some.trans
      (CFSG.StandardType.TypeA.recipeEquiv m E).symm
  exact ⟨(eJ.trans eSL.symm).trans e3⟩

end CFSG.StandardType.TablePThreeKG

end
