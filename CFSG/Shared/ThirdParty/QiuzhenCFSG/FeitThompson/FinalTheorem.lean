module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.FinalTheorem

namespace CFSG.GorensteinWalter
universe u

/-- A quasisimple group has even order. -/
public theorem quasisimple_even_card
    {Q : Type u} [Group Q] [Finite Q]
    (hQ : IsQuasisimple Q) :
    2 ∣ Nat.card Q := by
  classical
  let : Nontrivial Q := hQ.1
  let : Group.IsPerfect Q := (Group.isPerfect_def).2 hQ.2.1
  by_contra hnot
  have hodd : Odd (Nat.card Q) := by
    rw [← Nat.not_even_iff_odd]
    intro heven
    exact hnot (even_iff_two_dvd.mp heven)
  have hsolv : Group.IsSolvable Q := odd_order_theorem Q hodd
  exact Group.IsPerfect.not_isSolvable Q hsolv

end CFSG.GorensteinWalter
