module

public import CFSG.LieType.SeitzGeneration.ExcWideThree.ConjFin
public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation
import CFSG.LieType.Chevalley.CLSOddE7RationalEightGroup
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.LieType.SeitzGeneration.ExcWideThree
open scoped Matrix
set_option linter.unusedSectionVars false

public theorem tw_diagramMap_conj_diag {L : Type} [Field L] (ω : Lˣ) (hω3 : ω ^ 3 = 1)
    (v : WeylGroup TwistTag.E6.tag) (k : Fin TwistTag.E6.tag.rank → ℕ)
    (hk : InvFixedZ v (fun j => (k j : ℤ))) :
    diagramMap TwistTag.E6 L *
        (canonicalRep (coxeterSystem TwistTag.E6.tag) L v *
          rootDiagUnit TwistTag.E6.tag (fun i => ω ^ k i) *
          (canonicalRep (coxeterSystem TwistTag.E6.tag) L v)⁻¹) *
        (diagramMap TwistTag.E6 L)⁻¹ =
      canonicalRep (coxeterSystem TwistTag.E6.tag) L v *
        rootDiagUnit TwistTag.E6.tag (fun i => ω ^ k i) *
        (canonicalRep (coxeterSystem TwistTag.E6.tag) L v)⁻¹ := by
  rw [canonicalRep_conj_rootDiagUnit]
  have h1 := diagramMap_mul_rootDiagUnit (t := TwistTag.E6) (K := L)
    (weylTuple v fun i => ω ^ k i)
  rw [h1, mul_inv_cancel_right]
  congr 1
  funext i
  have hinv : ∀ c : Fin TwistTag.E6.tag.rank, TwistTag.E6.perm (TwistTag.E6.perm c) = c := by
    intro c
    revert c
    decide
  have hs : TwistTag.E6.perm.symm i = TwistTag.E6.perm i := by
    rw [Equiv.symm_apply_eq, hinv]
  simp only [weylTuple]
  rw [hs]
  have e1 := Assembly.rootChar_zeta (L := L) ω k
    (v⁻¹ • (Pi.single (TwistTag.E6.perm i) 1 : Fin TwistTag.E6.tag.rank → ℤ))
  have e2 := Assembly.rootChar_zeta (L := L) ω k
    (v⁻¹ • (Pi.single i 1 : Fin TwistTag.E6.tag.rank → ℤ))
  exact e1.trans ((zpow_eq_zpow_of_dvd hω3 (hk i)).trans e2.symm)

end CFSG.LieType.SeitzGeneration.ExcHighThree
