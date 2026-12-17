module

public import Certificates.Certificate101


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk13_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk13[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch101.c8FourActionRecord832_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord833_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord834_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord835_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord836_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord837_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord838_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord839_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord840_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord841_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord842_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord843_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord844_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord845_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord846_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord847_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord848_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord849_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord850_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord851_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord852_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord853_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord854_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord855_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord856_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord857_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord858_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord859_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord860_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord861_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord862_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord863_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord864_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord865_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord866_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord867_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord868_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord869_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord870_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord871_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord872_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord873_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord874_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord875_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord876_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord877_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord878_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord879_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord880_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord881_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord882_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord883_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord884_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord885_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord886_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord887_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord888_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord889_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord890_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord891_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord892_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord893_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord894_covered
  · exact CertificateChecks.Batch101.c8FourActionRecord895_covered

theorem c8FourActionChunk13_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk13[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch101.c8FourActionRecord832_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord833_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord834_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord835_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord836_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord837_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord838_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord839_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord840_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord841_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord842_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord843_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord844_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord845_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord846_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord847_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord848_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord849_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord850_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord851_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord852_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord853_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord854_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord855_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord856_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord857_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord858_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord859_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord860_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord861_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord862_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord863_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord864_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord865_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord866_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord867_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord868_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord869_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord870_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord871_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord872_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord873_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord874_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord875_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord876_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord877_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord878_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord879_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord880_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord881_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord882_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord883_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord884_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord885_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord886_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord887_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord888_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord889_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord890_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord891_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord892_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord893_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord894_bounded
  · exact CertificateChecks.Batch101.c8FourActionRecord895_bounded

end CFSG.LargeEvenClassification.Helpers
