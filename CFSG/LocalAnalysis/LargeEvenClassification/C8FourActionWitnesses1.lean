module

public import Certificates.Certificate97


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk1_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk1[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch97.c8FourActionRecord64_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord65_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord66_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord67_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord68_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord69_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord70_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord71_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord72_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord73_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord74_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord75_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord76_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord77_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord78_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord79_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord80_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord81_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord82_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord83_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord84_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord85_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord86_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord87_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord88_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord89_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord90_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord91_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord92_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord93_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord94_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord95_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord96_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord97_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord98_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord99_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord100_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord101_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord102_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord103_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord104_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord105_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord106_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord107_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord108_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord109_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord110_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord111_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord112_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord113_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord114_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord115_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord116_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord117_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord118_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord119_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord120_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord121_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord122_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord123_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord124_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord125_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord126_covered
  · exact CertificateChecks.Batch97.c8FourActionRecord127_covered

theorem c8FourActionChunk1_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk1[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch97.c8FourActionRecord64_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord65_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord66_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord67_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord68_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord69_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord70_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord71_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord72_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord73_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord74_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord75_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord76_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord77_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord78_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord79_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord80_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord81_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord82_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord83_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord84_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord85_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord86_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord87_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord88_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord89_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord90_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord91_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord92_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord93_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord94_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord95_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord96_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord97_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord98_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord99_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord100_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord101_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord102_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord103_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord104_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord105_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord106_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord107_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord108_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord109_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord110_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord111_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord112_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord113_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord114_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord115_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord116_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord117_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord118_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord119_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord120_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord121_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord122_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord123_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord124_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord125_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord126_bounded
  · exact CertificateChecks.Batch97.c8FourActionRecord127_bounded

end CFSG.LargeEvenClassification.Helpers
