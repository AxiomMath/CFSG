module

public import CFSG.LocalAnalysis.StandardType.GGExcKGSFDefs

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Universal
  CFSG.LieType.RootSystem CFSG.Assembly.LowTwoRank

section Universal

theorem ggU_finite_exc {t : StatedLieTag} (ht : GGExcFive t) {n f : ℕ}
    (hadm : GGKnownAdm t n f) : Finite (ggU t n f).K := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · change Finite (CFSG.Blueprint.Chevalley.adjointGroup .F4 (GaloisField 2 f))
    exact LieType.Chevalley.generated_group_finite _ _
  · change Finite (CFSG.LieType.Steinberg.Exceptional.e6UniversalGroup 2 f)
    exact LieKnownR2.OddCenter.finite_minGroup_two (D := CFSG.LieType.Steinberg.Minuscule.e6Data)
      CFSG.LieType.Steinberg.Minuscule.e6Data_valid _
  · change Finite (CFSG.LieType.Steinberg.Exceptional.e7UniversalGroup 2 f)
    exact LieKnownR2.OddCenter.finite_minGroup_two (D := CFSG.LieType.Steinberg.Minuscule.e7Data)
      CFSG.LieType.Steinberg.Minuscule.e7Data_valid _
  · change Finite (CFSG.Blueprint.Chevalley.adjointGroup .E8 (GaloisField 2 f))
    exact LieType.Chevalley.generated_group_finite _ _
  · change Finite (CFSG.LieType.Steinberg.Exceptional.twistedE6Group 2 f)
    have hfin : Finite ↥(CFSG.LieType.Steinberg.Minuscule.e6Data_valid.minGroup
        (GaloisField 2 (2 * f))) :=
      LieKnownR2.OddCenter.finite_minGroup_two (D := CFSG.LieType.Steinberg.Minuscule.e6Data)
        CFSG.LieType.Steinberg.Minuscule.e6Data_valid _
    infer_instance

end Universal

end CFSG.StandardType
