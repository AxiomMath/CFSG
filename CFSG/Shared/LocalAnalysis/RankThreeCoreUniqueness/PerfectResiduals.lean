module

public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.PerfectResiduals

namespace CFSG.SignalizerFunctorTheorem.Nonsolvable
variable {G : Type*} [Group G]

public theorem isPerfect_perfectResidual_map [Finite G] (Y : Subgroup G) :
    Group.IsPerfect ((CFSG.perfectResidual Y).map Y.subtype) :=
  CFSG.RankThreeCoreUniqueness.Helpers.finite_perfectResidualOf_isPerfect Y

end CFSG.SignalizerFunctorTheorem.Nonsolvable

namespace CFSG.RankThree.PartTwo.Sec16.Kcd166
open CFSG
open CFSG.RankThreeCoreUniqueness.Helpers

public theorem perfectResidual_surjects_to_perfect_image {G Image : Type*} [Group G]
    [Finite G] [Group Image] [Group.IsPerfect Image] (f : G →* Image)
    (hf : Function.Surjective f) : (CFSG.perfectResidual G).map f = ⊤ := by
  have h := finite_perfectResidual_surjects_to_perfect_image f hf
  rwa [show CFSG.RankThreeCoreUniqueness.Helpers.perfectResidual G =
    CFSG.perfectResidual G from rfl] at h

end CFSG.RankThree.PartTwo.Sec16.Kcd166
