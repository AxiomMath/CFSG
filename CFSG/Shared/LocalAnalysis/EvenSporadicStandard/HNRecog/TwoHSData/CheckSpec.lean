module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.Words
public import Certificates.Kernel.HN1408.Words
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.CheckSpec
import Certificates.Kernel.HN1408.EnumH

namespace CFSG.KD.HN1408
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.Sporadic.Th

public theorem repW {w : List Nat} (hw : lettersOK w = true) : Rep 1408 (tabW w) (elemW w) :=
  rep_elemW_of_gensOK gensOK_true (wordOK_of hw)

end CFSG.KD.HN1408
