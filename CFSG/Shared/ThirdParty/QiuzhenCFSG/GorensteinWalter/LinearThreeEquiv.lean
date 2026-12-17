module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.LinearRingEquiv
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.LinearThreeEquiv

namespace CFSG.Quasithin.Vol2.Ch10.SecD
open CFSG
open scoped MatrixGroups

public theorem isSolvable_psl2_three : Group.IsSolvable PSL(2, ZMod 3) := by
  have : Group.IsSolvable (alternatingGroup (Fin 4)) := alternatingGroup.isSolvable (by simp)
  exact Group.isSolvable_of_surjective
    (f := CFSG.GorensteinWalter.psl2_three_equiv_alternatingGroup.symm.toMonoidHom)
    (MulEquiv.surjective _)

end CFSG.Quasithin.Vol2.Ch10.SecD

namespace CFSG.ComponentClassification.CatFactsSp4
open Matrix
open Subgroup
open scoped commutatorElement
variable {K : Type} [Field K]

public theorem isSolvable_SL2_of_card_three [Finite K] (hK : Nat.card K = 3) :
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) K) := by
  have : Fintype K := Fintype.ofFinite K
  have hFcard : Fintype.card K = 3 := by
    simpa [Nat.card_eq_fintype_card] using hK
  let eK : ZMod 3 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_three hFcard
  let eP : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K ≃* alternatingGroup (Fin 4) :=
    (CFSG.GorensteinWalter.psl2RingEquiv eK).symm.trans
      CFSG.GorensteinWalter.psl2_three_equiv_alternatingGroup
  have : Group.IsSolvable (alternatingGroup (Fin 4)) := alternatingGroup.isSolvable (by simp)
  have : Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
    Group.isSolvable_of_isSolvable_injective (f := eP.toMonoidHom) eP.injective
  exact Group.isSolvable_of_ker_le_range (center (Matrix.SpecialLinearGroup (Fin 2) K)).subtype
    (QuotientGroup.mk' (center (Matrix.SpecialLinearGroup (Fin 2) K)))
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

end CFSG.ComponentClassification.CatFactsSp4
