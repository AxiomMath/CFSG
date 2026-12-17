module

public import Certificates.Certificate96


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk0_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk0[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch96.c8FourActionRecord0_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord1_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord2_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord3_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord4_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord5_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord6_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord7_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord8_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord9_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord10_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord11_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord12_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord13_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord14_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord15_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord16_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord17_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord18_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord19_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord20_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord21_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord22_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord23_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord24_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord25_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord26_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord27_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord28_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord29_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord30_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord31_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord32_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord33_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord34_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord35_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord36_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord37_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord38_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord39_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord40_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord41_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord42_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord43_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord44_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord45_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord46_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord47_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord48_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord49_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord50_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord51_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord52_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord53_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord54_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord55_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord56_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord57_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord58_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord59_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord60_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord61_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord62_covered
  · exact CertificateChecks.Batch96.c8FourActionRecord63_covered

theorem c8FourActionChunk0_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk0[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch96.c8FourActionRecord0_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord1_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord2_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord3_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord4_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord5_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord6_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord7_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord8_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord9_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord10_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord11_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord12_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord13_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord14_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord15_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord16_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord17_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord18_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord19_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord20_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord21_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord22_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord23_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord24_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord25_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord26_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord27_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord28_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord29_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord30_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord31_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord32_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord33_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord34_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord35_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord36_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord37_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord38_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord39_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord40_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord41_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord42_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord43_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord44_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord45_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord46_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord47_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord48_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord49_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord50_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord51_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord52_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord53_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord54_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord55_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord56_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord57_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord58_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord59_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord60_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord61_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord62_bounded
  · exact CertificateChecks.Batch96.c8FourActionRecord63_bounded

end CFSG.LargeEvenClassification.Helpers
