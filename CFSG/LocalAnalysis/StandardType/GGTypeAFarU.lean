module

public import CFSG.LocalAnalysis.StandardType.GGTypeAFarZpowers
public import CFSG.LocalAnalysis.StandardType.GGTypeAFarPComp
public import CFSG.LocalAnalysis.StandardType.GGTypeAFarEnd
public import CFSG.LocalAnalysis.StandardType.GGTypeAFarConfig

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.LieType.Universal.SpecialLinear Matrix

section U

variable {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
  {n f : ℕ} {y : G} {K : Subgroup G}

end U

end CFSG.StandardType
