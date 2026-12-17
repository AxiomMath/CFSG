module

public import CFSG.RankThree.SteinbergR3EUnitaryFieldDescent
import all CFSG.RankThree.SteinbergR3EUnitaryFieldDescent

public noncomputable section

namespace CFSG.HardMathSupport.Lang.Coordinator

open Matrix CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.GroupTheory.SteinbergBK (semilinearFixedSubfield)
open CFSG.RankThree.UnitaryDescent
open CFSG.LieType.Steinberg (exists_conjTr_mul_mul_eq_one)
open CFSG.LieType.BorelTits (unitaryInvolution unitaryInvolution_apply)
open CFSG.LieType.Universal.Unitary (conjTr)

variable {ℓ f : ℕ} {K : Type} [Field K]

end CFSG.HardMathSupport.Lang.Coordinator
