module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.Assembly.OrderReductions.LinearOrders

namespace CFSG.RankThree.PartTwo.Sec4.Item434RowsProof.SeitzL2
open CFSG
open CFSG.GorensteinWalter

public theorem card_psl2_mul_gcd (F : Type) [Field F] [Finite F] :
    Nat.card (PSL2 F) * Nat.gcd 2 (Nat.card F - 1) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  have h1 := (Subgroup.center
    (Matrix.SpecialLinearGroup (Fin 2) F)).card_eq_card_quotient_mul_card_subgroup
  rw [CFSG.OrderReductions.LinearOrders.card_specialLinear F 2 (by norm_num),
    CFSG.OrderReductions.LinearOrders.card_specialLinear_center F 2 (by norm_num)] at h1
  change Nat.card (Matrix.SpecialLinearGroup (Fin 2) F ⧸
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) * _ = _
  rw [← h1]
  simp

end CFSG.RankThree.PartTwo.Sec4.Item434RowsProof.SeitzL2
