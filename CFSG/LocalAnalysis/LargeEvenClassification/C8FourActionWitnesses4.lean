module

public import Certificates.Certificate104


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk4_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk4[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch104.c8FourActionRecord256_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord257_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord258_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord259_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord260_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord261_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord262_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord263_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord264_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord265_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord266_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord267_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord268_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord269_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord270_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord271_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord272_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord273_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord274_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord275_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord276_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord277_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord278_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord279_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord280_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord281_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord282_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord283_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord284_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord285_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord286_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord287_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord288_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord289_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord290_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord291_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord292_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord293_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord294_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord295_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord296_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord297_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord298_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord299_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord300_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord301_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord302_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord303_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord304_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord305_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord306_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord307_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord308_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord309_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord310_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord311_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord312_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord313_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord314_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord315_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord316_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord317_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord318_covered
  · exact CertificateChecks.Batch104.c8FourActionRecord319_covered

theorem c8FourActionChunk4_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk4[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch104.c8FourActionRecord256_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord257_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord258_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord259_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord260_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord261_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord262_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord263_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord264_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord265_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord266_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord267_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord268_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord269_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord270_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord271_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord272_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord273_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord274_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord275_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord276_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord277_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord278_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord279_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord280_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord281_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord282_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord283_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord284_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord285_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord286_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord287_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord288_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord289_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord290_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord291_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord292_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord293_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord294_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord295_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord296_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord297_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord298_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord299_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord300_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord301_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord302_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord303_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord304_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord305_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord306_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord307_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord308_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord309_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord310_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord311_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord312_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord313_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord314_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord315_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord316_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord317_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord318_bounded
  · exact CertificateChecks.Batch104.c8FourActionRecord319_bounded

end CFSG.LargeEvenClassification.Helpers
