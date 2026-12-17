module

public import CFSG.LocalAnalysis.ComponentClassification.FixedCommutingProduct
public import CFSG.LocalAnalysis.SeitzReduction.LinearPilotRigidityFieldRigid

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem autFixSubgroup_eq_fixedSubgroup {G : Type*} [Group G] (α : MulAut G) :
    autFixSubgroup α = CFSG.ComponentClassification.FixedCommutingProduct.fixedSubgroup α := by
  ext x
  rfl

end CFSG.SeitzReduction.LinearPilot
