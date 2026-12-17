module

public import Certificates.Certificate106


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk6_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk6[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch106.c8FourActionRecord384_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord385_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord386_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord387_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord388_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord389_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord390_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord391_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord392_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord393_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord394_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord395_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord396_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord397_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord398_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord399_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord400_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord401_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord402_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord403_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord404_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord405_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord406_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord407_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord408_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord409_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord410_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord411_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord412_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord413_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord414_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord415_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord416_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord417_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord418_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord419_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord420_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord421_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord422_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord423_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord424_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord425_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord426_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord427_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord428_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord429_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord430_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord431_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord432_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord433_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord434_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord435_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord436_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord437_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord438_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord439_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord440_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord441_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord442_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord443_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord444_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord445_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord446_covered
  · exact CertificateChecks.Batch106.c8FourActionRecord447_covered

theorem c8FourActionChunk6_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk6[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch106.c8FourActionRecord384_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord385_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord386_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord387_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord388_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord389_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord390_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord391_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord392_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord393_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord394_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord395_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord396_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord397_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord398_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord399_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord400_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord401_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord402_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord403_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord404_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord405_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord406_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord407_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord408_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord409_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord410_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord411_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord412_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord413_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord414_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord415_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord416_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord417_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord418_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord419_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord420_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord421_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord422_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord423_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord424_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord425_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord426_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord427_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord428_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord429_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord430_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord431_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord432_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord433_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord434_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord435_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord436_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord437_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord438_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord439_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord440_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord441_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord442_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord443_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord444_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord445_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord446_bounded
  · exact CertificateChecks.Batch106.c8FourActionRecord447_bounded

end CFSG.LargeEvenClassification.Helpers
