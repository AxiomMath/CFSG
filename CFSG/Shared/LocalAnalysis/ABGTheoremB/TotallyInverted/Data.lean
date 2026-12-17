module

public import CFSG.LocalAnalysis.ABGTheoremB.TotallyInverted.Data
import CFSG.LocalAnalysis.ABGTheoremB.SettingAPI

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

omit [Finite G] in
public theorem xs_mem_T (i : Fin 3) : σ.xs i ∈ σ.T := by
  fin_cases i
  · exact σ.x_mem_T
  · exact σ.x₂_mem_T
  · exact σ.T.mul_mem σ.x_mem_T σ.x₂_mem_T

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy
