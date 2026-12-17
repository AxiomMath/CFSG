module

public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CanonicalLocalObstruction

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.L102

public theorem map_perfectResidual_of_surjective {A B : Type*} [Group A] [Group B] [Finite A]
    (f : A →* B) (hf : Function.Surjective f) :
    (CFSG.perfectResidual A).map f = CFSG.perfectResidual B := by
  have := Finite.of_surjective f hf
  exact CFSG.RankThreeCoreUniqueness.Helpers.finite_perfectResidual_map_eq f hf

end CFSG.GH74.GLS.Stage2.Bender.Thm2.L102
