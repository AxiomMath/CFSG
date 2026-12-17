module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyGL3Irred
public import Mathlib.GroupTheory.IsPerfect
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyLinearBinary

namespace CFSG.QuasithinUnique.Setup.Family

public theorem GL32_isPerfect : Group.IsPerfect GL32 := by
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) :=
    ClassicalModels.specialLinear_isPerfect_of_three_le le_rfl
  exact Group.IsPerfect.ofSurjective (f := (slEquivGL 3).toMonoidHom) (slEquivGL 3).surjective

end CFSG.QuasithinUnique.Setup.Family
