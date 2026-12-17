module

public import CFSG.LocalAnalysis.AGLEmbedding.LemmaBDefs
public import CFSG.LocalAnalysis.AGLEmbedding.BlockFoundationsPLType
import CFSG.LocalAnalysis.AGLEmbedding.BlockTransvectionCyclicCenter
import CFSG.LocalAnalysis.AGLEmbedding.AscEightSix
import CFSG.LocalAnalysis.RankThreeTheoremC.D2LocalCGT3

public section

namespace CFSG.AGLEmbedding

theorem citedBlockTransvectionCyclic_holds
    (hTPLT : CitedBlockTransvectionPLType) : CitedBlockTransvectionCyclic :=
  CFSG.AGLEmbedding.citedBlockTransvectionCyclic_of_sp
    (CFSG.AGLEmbedding.asc81bEightSix_of_tenThree CFSG.LocalAnalysis.RankThreeTheoremC.bhsLocalCStar_proved) hTPLT

end CFSG.AGLEmbedding
