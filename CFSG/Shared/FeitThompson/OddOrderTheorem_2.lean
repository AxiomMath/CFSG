module

public import CFSG.GH74.GLS.Basic
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.GH74.GLS.Stage1.Thm6.Prod.Resid

namespace CFSG.GH74.GLS.Stage2.Final.LayerFD

public theorem perfect_le_oPrimeResidual {Q : Type*} [Group Q] [Finite Q] {K : Subgroup Q}
    (hK : Group.IsPerfect K) : K ≤ oPrimeResidual 2 Q := by
  have : (oPrimeResidual 2 Q).Normal := CFSG.GH74.GLS.Stage1.Thm6.Prod.oPrimeResidual_normal 2 Q
  have hodd : Odd (Nat.card (Q ⧸ oPrimeResidual 2 Q)) := odd_index_oPrimeResidual Q
  have hsolv : Group.IsSolvable (Q ⧸ oPrimeResidual 2 Q) := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have himg : K.map (QuotientGroup.mk' (oPrimeResidual 2 Q)) = ⊥ := by
    by_contra hne
    have : Nontrivial ↥(K.map (QuotientGroup.mk' (oPrimeResidual 2 Q))) :=
      (Subgroup.nontrivial_iff_ne_bot _).2 hne
    have := hK
    have : Group.IsPerfect ↥(K.map (QuotientGroup.mk' (oPrimeResidual 2 Q))) :=
      Group.IsPerfect.map (QuotientGroup.mk' (oPrimeResidual 2 Q))
    exact Group.IsPerfect.not_isSolvable ↥(K.map (QuotientGroup.mk' (oPrimeResidual 2 Q))) inferInstance
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at himg

end CFSG.GH74.GLS.Stage2.Final.LayerFD
