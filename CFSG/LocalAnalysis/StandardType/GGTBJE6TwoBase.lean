module

public import CFSG.LocalAnalysis.StandardType.GGLangRootSL2Rational
public import CFSG.LocalAnalysis.StandardType.GGLangCorootPair

public section

namespace CFSG.StandardType.E6Two

open CFSG CFSG.Assembly CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.LieType.AlgebraicGroups
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.RankThree.Chevalley CFSG.LocalAnalysis.ComponentInitial

open Matrix
open scoped MatrixGroups commutatorElement

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private theorem WSL_eq_uvu {L : Type} [Field L] [CharP L 2] :
    (WSL : SL(2, L)) = uSL 1 * vSL 1 * uSL 1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_vSL, coe_WSL]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.neg_eq, one_add_one_eq_two,
      CharTwo.two_eq_zero]

private theorem WSL_eq_vuv {L : Type} [Field L] [CharP L 2] :
    (WSL : SL(2, L)) = vSL 1 * uSL 1 * vSL 1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_vSL, coe_WSL]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.neg_eq, one_add_one_eq_two,
      CharTwo.two_eq_zero]


theorem rootSL2_neg_WSL_of_charTwo
    {τ : Tag} {L : Type} [Field L] [CharP L 2] {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) :
    rootSL2 τ L (-β) WSL = rootSL2 τ L β WSL := by
  have h1 : rootSL2 τ L (-β) WSL =
      pinnedX τ L (-β) 1 * pinnedX τ L β 1 * pinnedX τ L (-β) 1 := by
    rw [WSL_eq_uvu (L := L), map_mul, map_mul, rootSL2_uSL_of_charTwo (IsRoot.neg hβ),
      rootSL2_vSL_of_charTwo (IsRoot.neg hβ), neg_neg]
  have h2 : rootSL2 τ L β WSL =
      pinnedX τ L (-β) 1 * pinnedX τ L β 1 * pinnedX τ L (-β) 1 := by
    rw [WSL_eq_vuv (L := L), map_mul, map_mul, rootSL2_uSL_of_charTwo hβ,
      rootSL2_vSL_of_charTwo hβ]
  rw [h1, h2]

end CFSG.StandardType.E6Two

end
