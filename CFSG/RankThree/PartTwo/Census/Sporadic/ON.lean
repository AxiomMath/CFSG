module

public import CFSG.RankThree.PartTwo.Census.Sporadic.NotCharTwoFacts
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.Seed.ON
public import CFSG.Sporadic.ON
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import Certificates.Kernel.Census.NC2.ONFacts

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

theorem not_isCharTwoType_ON :
    ¬ CFSG.Assembly.IsCharTwoType NativeSporadic.ON :=
  not_isCharTwoType_of_nc2Facts CertificateChecks.KernelNC2.ON.facts (by
    rw [show Nat.card NativeSporadic.ON = 460815505920 from CFSG.Sporadic.ON.card_ON_eq,
      k32_factorization_two (show 460815505920 = 2 ^ 9 * 900030285 by norm_num) (by norm_num)])

theorem excluded433_ON :
    Excluded433 (.sporadic .ONan) :=
  excluded433_sporadic_of_not_isCharTwoType (T := NativeSporadic.Carrier .ONan)
    (fun _ => CFSG.QuasithinUnique.SQTK.nonempty_mulEquiv_carrier_ON) not_isCharTwoType_ON

end CFSG.RankThree.PartTwo.Census
