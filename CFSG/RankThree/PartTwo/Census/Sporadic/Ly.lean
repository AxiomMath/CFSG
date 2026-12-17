module

public import CFSG.RankThree.PartTwo.Census.Sporadic.NotCharTwoFacts
public import CFSG.RankThree.PartTwo.Census.Sporadic.LyBridge
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import Certificates.Kernel.Census.NC2.LyFacts

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

theorem not_isCharTwoType_Ly :
    ¬ CFSG.Assembly.IsCharTwoType NativeSporadic.Ly :=
  not_isCharTwoType_of_nc2Facts CertificateChecks.KernelNC2.Ly.facts (by
    rw [show Nat.card NativeSporadic.Ly = 51765179004000000 from CFSG.Sporadic.Ly.card_Ly',
      k32_factorization_two (show 51765179004000000 = 2 ^ 8 * 202207730484375 by norm_num)
        (by norm_num)])

theorem excluded433_Ly :
    Excluded433 (.sporadic .Ly) :=
  @excluded433_sporadic_of_not_isCharTwoType .Ly NativeSporadic.Ly Units.instGroup
    (fun h => @nonempty_mulEquiv_Ly h) not_isCharTwoType_Ly

end CFSG.RankThree.PartTwo.Census
