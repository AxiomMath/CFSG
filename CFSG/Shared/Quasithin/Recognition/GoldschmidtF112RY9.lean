module

public import CFSG.Quasithin.Recognition.GoldschmidtF112RY9
import CFSG.Quasithin.EmptyFaithful.S1422Basic

namespace CFSG.Quasithin.F112R.St84
open CFSG.Open
open CFSG.Quasithin
open scoped Pointwise commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem f112sa_card_L2 {L2 : Subgroup H} (h2 : VA5 L2) :
    Nat.card ↥L2 = 60 * Nat.card ↥(pCoreOf 2 L2) := by
  rw [CFSG.Quasithin.H13.card_eq_card_oTwoQuot_mul_card_pCoreOf L2,
    IsL2Quot.card (by norm_num) h2]
  norm_num

end CFSG.Quasithin.F112R.St84
