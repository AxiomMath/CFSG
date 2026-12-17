module

public import Certificates.Data.ParrottSpin
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.RankThree.GF2n.Parrott

public theorem v_add_self (x : V) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.RankThree.GF2n.Parrott

public lemma b_comm (v w : V) : b v w = b w v := by
  unfold b
  rw [add_comm w v]
  calc q (v + w) + q v + q w = q (v + w) + (q v + q w) := add_assoc _ _ _
    _ = q (v + w) + (q w + q v) := by rw [add_comm (q v) (q w)]
    _ = q (v + w) + q w + q v := (add_assoc _ _ _).symm

end CFSG.RankThree.GF2n.Parrott
