module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyGL3Irred
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Order.CompletePartialOrder

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell
open Subgroup
open CFSG.QuasithinUnique.Setup.Family
open scoped Pointwise

public theorem lie2_center_GL32 : Subgroup.center GL32 = ⊥ := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, eq_bot_iff]
  rintro _ ⟨r, rfl⟩
  rw [Subsingleton.elim r 1, map_one]
  exact Subgroup.one_mem _

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell
