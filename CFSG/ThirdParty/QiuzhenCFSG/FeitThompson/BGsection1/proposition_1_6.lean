module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.proposition_1_5

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

public section

theorem CFSG.proposition_1_6_a {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
    [MulDistribMulAction A G] (hsolv : Group.IsSolvable G) (hcoprime : Nat.Coprime (Nat.card A) (Nat.card G)) :
    fixedPointSubgroup A G ⊔ commutatorAction (A := A) (G := G) = ⊤ := by
  simpa using
    fixedPointSubgroup_sup_commutatorAction_eq_top_of_solvable_coprime
      (G := G) (A := A) hsolv hcoprime


end
