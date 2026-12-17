module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.Assembly.ComponentTypeDefs
import CFSG.GroupTheory.LocalCores.Components
import CFSG.GroupTheory.LocalCores.Fitting

public section

namespace CFSG.Holt.General.NoRelevant

open MulAction Subgroup CFSG.ABGLocalTools

section Cores

variable {X : Type*} [Group X] [Finite X]

theorem generalizedFitting_normal : (generalizedFitting X).Normal := by
  have := CFSG.LocalCores.layer_characteristic (G := X)
  have : (fittingSubgroup X).Normal := (CFSG.LocalCores.fitting_nilpotent (G := X)).2.1
  simp only [CFSG.generalizedFitting.eq_sup]
  infer_instance

end Cores

section Normalizers

variable {G : Type*} [Group G]

end Normalizers

end CFSG.Holt.General.NoRelevant
