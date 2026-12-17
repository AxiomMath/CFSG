module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFieldFourRoots
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData

namespace CFSG.Quasithin.SBd19F
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.LocalAnalysis.ComponentInitial.LinearFieldFour
open scoped commutatorElement
variable {k : Type} [Field k]

public theorem xMat_mem_unitriangular (a : k) : xMat a ∈ unitriangular 3 k := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [xMat, xM]
  · fin_cases i <;> simp [xMat, xM]

end CFSG.Quasithin.SBd19F

namespace CFSG.Quasithin.SBd19F
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.LocalAnalysis.ComponentInitial.LinearFieldFour
open scoped commutatorElement
variable {k : Type} [Field k]

public theorem yMat_mem_unitriangular (b : k) : yMat b ∈ unitriangular 3 k := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [yMat, yM]
  · fin_cases i <;> simp [yMat, yM]

end CFSG.Quasithin.SBd19F
