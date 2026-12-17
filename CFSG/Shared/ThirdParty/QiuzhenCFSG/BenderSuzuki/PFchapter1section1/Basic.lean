module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.Basic
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

namespace CFSG.BenderSuzuki.PFchapter1section1

public theorem rightConjugate_rightConjugate
    {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    rightConjugate (rightConjugate H a) b = rightConjugate H (a * b) := by
  simp [rightConjugate, Subgroup.conjBy_conjBy, mul_inv_rev]

end CFSG.BenderSuzuki.PFchapter1section1
