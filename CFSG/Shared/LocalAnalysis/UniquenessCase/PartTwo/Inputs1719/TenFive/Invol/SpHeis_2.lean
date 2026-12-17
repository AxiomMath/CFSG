module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive.Invol.SpHeis

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher (formJ)
variable {r : ℕ} {K : Type} [Field K]

public theorem spT_smul_left (c : K) (a b : Fin r ⊕ Fin r → K) :
    spT (c • a) b = c • spT a b := by
  simp only [spT, Matrix.mulVec_smul, Matrix.vecMulVec_smul]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher (formJ formJ_map mul_transpose_formJ_mul smul_formJ_injective)
variable {r : ℕ} {K : Type} [Field K]

public lemma spForm_smul_right (c : K) (y z : Fin r ⊕ Fin r → K) :
    spForm y (c • z) = c * spForm y z := by
  unfold spForm
  rw [Matrix.mulVec_smul, dotProduct_smul]
  rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher (formJ)
variable {r : ℕ} {K : Type} [Field K]

public theorem spN_smul_right (t : K) (a c : Fin r ⊕ Fin r → K) :
    spN a (t • c) = t • spN a c := by
  ext i j
  simp only [spN, spT, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply,
    Matrix.mulVec_smul, smul_eq_mul]
  ring

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
