module

public import CFSG.LieType.Chevalley.GraphFixedParabolicRootFactors
public import CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRootStd

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.Gen
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem one_notMem_orbitUnion_J0 :
    (1 : Fin TwistTag.E6.tag.rank) ∉ TwistTag.E6.orbitUnion J0 := by
  rw [TwistTag.mem_orbitUnion]
  rintro ⟨a, ha, hi⟩
  have ha' : a ≠ a2 := ha
  exact ha' (((TwistTag.mem_orbit_iff TwistTag.E6).1 hi).symm.trans (by decide))

end CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.Gen
