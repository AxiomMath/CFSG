module

public import CFSG.Monster.GMS.Leech.Main
public import CFSG.Monster.GMS.Griess13.ChecksUniqueness
public import CFSG.Sporadic.Co1.Module.Pairs
public import CFSG.Monster.GMS.Leech.OddPairs
public import CFSG.Sporadic.Co1.Module.OddCent

public section

namespace CFSG.Monster.GMS

theorem leechPairStatement :
    LeechPairStatement :=
  leechPairStatement_of CFSG.Monster.GMS.Griess13.Co1Data.co1_module_uniqueness co1PairFacts

theorem leechStatement :
    LeechStatement :=
  leechStatement_of CFSG.Monster.GMS.Griess13.Co1Data.co1_module_uniqueness co1PairFacts co1InvolutionFacts

theorem leechCosetStatement :
    LeechCosetStatement :=
  leechCosetStatement_of CFSG.Monster.GMS.Griess13.Co1Data.co1_module_uniqueness co1InvolutionFacts

theorem leechInvolutionStatement :
    LeechInvolutionStatement :=
  leechInvolutionStatement_of CFSG.Monster.GMS.Griess13.Co1Data.co1_module_uniqueness co1InvolutionFacts

theorem leechOddPairStatement :
    LeechOddPairStatement :=
  leechOddPairStatement_of CFSG.Monster.GMS.Griess13.Co1Data.co1_module_uniqueness co1InvolutionFacts
    CFSG.Sporadic.Co1.Module.Odd.co1OddPairFacts

end CFSG.Monster.GMS
