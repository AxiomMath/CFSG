module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConjAction
public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.NoncyclicAbelianPGroup

namespace CFSG.Walter.Transitivity
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_centralizer_of_smul_eq {V Q : Subgroup G} [Subgroup.Normalizes V Q]
    {v : V} {x : Q} (h : v • x = x) :
    (x : G) ∈ Subgroup.centralizer ({(v : G)} : Set G) := by
  have h' : (v : G) * x * (v : G)⁻¹ = x := by
    simpa only [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe] using
      congrArg Subtype.val h
  rw [mul_inv_eq_iff_eq_mul] at h'
  exact Subgroup.mem_centralizer_singleton_iff.mpr h'.symm

end CFSG.Walter.Transitivity
