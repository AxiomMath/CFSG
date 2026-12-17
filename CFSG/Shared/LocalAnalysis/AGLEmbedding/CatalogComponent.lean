module

public import CFSG.Foundations.Catalog
public import CFSG.LocalAnalysis.AGLEmbedding.CatalogComponent

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open CFSG.AGLEmbedding (CatalogSimpleSections catalogSimpleSections_of_isKProper)

public theorem cfsgIsKGroup_of_catalogSimpleSections {X : Type} [Group X] [Finite X]
    (hX : CatalogSimpleSections X) : CFSG.IsKGroup X :=
  CFSG.KCore.KGroupNonab.kGroupAllSimple CFSG.Assembly.inCatalog_isoInvariant
    CFSG.Assembly.inCatalog_containsAbelianSimple
    (CFSG.AGLEmbedding.catalogSimpleSections_iff_isKGroup.mp hX)

end CFSG.LocalAnalysis.RankThreeTheoremC
