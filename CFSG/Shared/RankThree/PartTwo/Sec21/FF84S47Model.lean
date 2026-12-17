module

public import CFSG.RankThree.PartTwo.Sec21.FF84S4Model
import CFSG.RankThree.PartTwo.Sec21.FF84S3M0
import CFSG.RankThree.PartTwo.Sec21.FF84S47Model

namespace CFSG.RankThree.PartTwo.Sec21.FF84.S4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF84
open CFSG.RankThree.PartTwo.Sec21.FF84.S3 (P8 A8s card_inf_of_cycleType3 cycleType_c M0_card_cen)

public theorem cc_eq_formPerm' : cc = (List.formPerm [0, 1, 2] : P8) := by decide +kernel

end CFSG.RankThree.PartTwo.Sec21.FF84.S4
