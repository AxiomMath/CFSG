module

public import Certificates.Certificate107


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk7_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk7[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch107.c8FourActionRecord448_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord449_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord450_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord451_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord452_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord453_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord454_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord455_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord456_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord457_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord458_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord459_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord460_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord461_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord462_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord463_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord464_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord465_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord466_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord467_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord468_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord469_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord470_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord471_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord472_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord473_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord474_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord475_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord476_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord477_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord478_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord479_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord480_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord481_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord482_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord483_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord484_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord485_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord486_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord487_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord488_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord489_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord490_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord491_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord492_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord493_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord494_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord495_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord496_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord497_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord498_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord499_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord500_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord501_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord502_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord503_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord504_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord505_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord506_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord507_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord508_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord509_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord510_covered
  · exact CertificateChecks.Batch107.c8FourActionRecord511_covered

theorem c8FourActionChunk7_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk7[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch107.c8FourActionRecord448_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord449_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord450_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord451_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord452_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord453_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord454_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord455_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord456_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord457_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord458_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord459_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord460_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord461_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord462_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord463_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord464_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord465_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord466_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord467_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord468_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord469_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord470_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord471_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord472_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord473_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord474_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord475_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord476_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord477_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord478_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord479_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord480_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord481_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord482_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord483_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord484_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord485_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord486_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord487_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord488_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord489_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord490_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord491_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord492_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord493_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord494_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord495_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord496_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord497_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord498_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord499_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord500_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord501_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord502_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord503_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord504_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord505_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord506_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord507_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord508_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord509_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord510_bounded
  · exact CertificateChecks.Batch107.c8FourActionRecord511_bounded

end CFSG.LargeEvenClassification.Helpers
