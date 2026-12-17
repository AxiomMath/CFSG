module

public import CFSG.Open.StatedDefs
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Adapters.SpecialLinearPerfect
import CFSG.Blueprint.Chevalley

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie
open Matrix
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.Quasithin.B513N.perfect_statedSL3 (F : Type) [Field F] : Group.IsPerfect (StatedSL 3 F) := by
  have := ClassicalModels.specialLinear_isPerfect_of_three_le (K := F) (n := 3)
    (by norm_num)
  exact Group.IsPerfect.ofSurjective
    (f := (specialLinearGroupEquivStatedSL 3 F).toMonoidHom)
    (specialLinearGroupEquivStatedSL 3 F).surjective

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.Quasithin.S153E59
open CFSG.Assembly.LowTwoRank
open scoped commutatorElement

public theorem statedSL_center {s : ↥(StatedSL 3 (ZMod 2))} (hs : ∀ t, s * t = t * s) : s = 1 := by
  let e := specialLinearGroupEquivStatedSL 3 (ZMod 2)
  have hc : e.symm s ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    have := hs (e g)
    have h2 := congrArg e.symm this
    simpa using h2.symm
  rw [CFSG.LocalAnalysis.ComponentInitial.center_SL_three_zmod_two_eq_bot, Subgroup.mem_bot] at hc
  exact e.symm.injective (by simpa using hc)

end CFSG.Quasithin.S153E59
