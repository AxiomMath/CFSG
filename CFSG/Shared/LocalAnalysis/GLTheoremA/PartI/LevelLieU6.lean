module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLieU6Aut
import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLieU6
import CFSG.Mathlib.GroupTheory.IsPerfect

namespace CFSG.LocalAnalysis.GLTheoremA.KD1912
open CFSG.Open
open CFSG.Fischer
open CFSG.LocalAnalysis.GLTheoremA.CatB.U52Layer
open CFSG.LocalAnalysis.GLTheoremA.LevelLieU6

public theorem center_six : Subgroup.center S6 = ⊥ := by
  have := isSimple_S6
  have : Group.IsPerfect M6 :=
    CFSG.ClassicalGroups.Unitary.isPerfect_statedSU (p := 2) (f := 1) (K := F4) hF4card
      (n := 6) (by norm_num) (by decide)
  exact center_eq_bot_of_isSimpleGroup_of_isPerfect

end CFSG.LocalAnalysis.GLTheoremA.KD1912
