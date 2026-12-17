module

public import CFSG.LocalAnalysis.AGLEmbedding.CaseTwoDefs
import CFSG.RankThree.PartOne.TCB.SchreierFinal

namespace CFSG.AGLEmbedding

public theorem kFactCatalogSchreier :
    KFactCatalogSchreier := by
  intro K _ _ hs hnonab hK
  have := hs
  exact RankThree.PartOne.TCB.schreierFor_inCatalog_holds K hnonab hK

end CFSG.AGLEmbedding
