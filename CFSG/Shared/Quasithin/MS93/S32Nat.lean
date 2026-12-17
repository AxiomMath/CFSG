module

public import CFSG.Quasithin.MS93.S32Nat
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_isTransNZ_statedSL_two (K : Type) [Field K] :
    CFSG.Quasithin.MS93.S32.IsTransNZ (CFSG.Open.StatedSL 2 K) := by
  intro x y hx hy
  obtain ⟨g, hg⟩ := exists_sl2_mulVec_eq (F := K) hx hy
  refine ⟨CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 2 K g, ?_⟩
  rw [CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL_coe]
  exact hg

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
