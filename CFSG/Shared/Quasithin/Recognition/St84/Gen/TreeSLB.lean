module

public import CFSG.Quasithin.Recognition.St84.AppTreeSAE
import CFSG.Quasithin.Recognition.St84.Gen.OTwoPrimeL2
import CFSG.Quasithin.Recognition.St84.Gen.TreeSLB

namespace CFSG.Quasithin.F112R.St84
open CFSG.Quasithin
open CFSG.Quasithin.F112R
open scoped Pointwise commutatorElement
variable {H : Type} [Group H] [Finite H]

public theorem f112sl_oTwoRes_le_oTwoPrime_P2' {L1 L2 S : Subgroup H} {n : ℕ} (hn : 2 ≤ n)
    (h2 : IsL2Quot n (oTwoQuot ↥L2)) :
    oTwoRes L2 ≤ oTwoPrime (f112saP2' L1 L2 S) := by
  have hq : IsL2Quot n (oTwoQuot ↥(oTwoRes L2)) := f112sl_oTwoRes_quot hn h2
  exact le_oTwoPrime_of_isL2Quot_of_two_le hn le_sup_left hq

end CFSG.Quasithin.F112R.St84
