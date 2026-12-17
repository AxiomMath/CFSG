module

public import Certificates.Certificate103


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk3_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk3[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch103.c8FourActionRecord192_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord193_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord194_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord195_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord196_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord197_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord198_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord199_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord200_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord201_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord202_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord203_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord204_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord205_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord206_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord207_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord208_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord209_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord210_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord211_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord212_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord213_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord214_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord215_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord216_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord217_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord218_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord219_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord220_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord221_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord222_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord223_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord224_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord225_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord226_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord227_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord228_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord229_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord230_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord231_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord232_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord233_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord234_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord235_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord236_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord237_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord238_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord239_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord240_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord241_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord242_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord243_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord244_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord245_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord246_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord247_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord248_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord249_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord250_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord251_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord252_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord253_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord254_covered
  · exact CertificateChecks.Batch103.c8FourActionRecord255_covered

theorem c8FourActionChunk3_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk3[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch103.c8FourActionRecord192_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord193_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord194_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord195_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord196_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord197_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord198_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord199_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord200_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord201_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord202_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord203_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord204_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord205_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord206_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord207_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord208_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord209_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord210_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord211_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord212_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord213_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord214_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord215_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord216_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord217_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord218_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord219_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord220_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord221_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord222_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord223_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord224_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord225_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord226_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord227_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord228_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord229_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord230_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord231_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord232_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord233_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord234_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord235_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord236_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord237_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord238_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord239_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord240_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord241_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord242_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord243_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord244_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord245_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord246_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord247_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord248_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord249_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord250_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord251_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord252_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord253_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord254_bounded
  · exact CertificateChecks.Batch103.c8FourActionRecord255_bounded

end CFSG.LargeEvenClassification.Helpers
