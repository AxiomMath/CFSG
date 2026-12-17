module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicFi24TwoB
public import Certificates.Certificate15027
import Certificates.Kernel.Sporadic.Fi24F4.JFinal

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.Fi24Prime

theorem twoB_facts_checked :
    TwoBPerfect ∧ TwoBQ fi24QR ∧ TwoBIrreducible fi24QR ∧ TwoBFaithful fi24QR ∧
      TwoBOrderFour fi24QR ∧ TwoBCentralizer :=
  twoB_facts Certificates.certificate15027 KD.Fi24F4.twoBJFacts_of

end CFSG.ComponentClassification.RankTwoSporadic.Fi24Prime
