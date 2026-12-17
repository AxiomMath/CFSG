module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.Defs
public import CFSG.Quasithin.H13.U4ParPoint

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.Quasithin.H13.U4Par
open KTabD (lineStab mem_lineStab)
variable {a : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 a K)

public theorem su4_lineStab_eq_parP : lineStab (hypSU h 2 0) (Pi.single ie1 1) = parP h := by
  ext g
  rw [mem_lineStab, mem_parP_iff h g]
  constructor
  · rintro ⟨c, hc⟩ a ha
    have h := congrFun hc a
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_eq_of_ne ha,
      smul_zero] at h
    exact h
  · intro hcol
    refine ⟨((g : GL Ix K) : Matrix Ix Ix K) ie1 ie1, ?_⟩
    funext a
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply]
    by_cases ha : a = ie1
    · rw [ha]
      simp [smul_eq_mul]
    · simp [hcol a ha, Pi.single_eq_of_ne ha]

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
