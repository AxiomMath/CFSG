module

public import Certificates.Certificate105


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk5_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk5[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch105.c8FourActionRecord320_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord321_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord322_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord323_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord324_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord325_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord326_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord327_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord328_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord329_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord330_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord331_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord332_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord333_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord334_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord335_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord336_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord337_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord338_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord339_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord340_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord341_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord342_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord343_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord344_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord345_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord346_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord347_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord348_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord349_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord350_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord351_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord352_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord353_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord354_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord355_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord356_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord357_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord358_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord359_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord360_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord361_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord362_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord363_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord364_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord365_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord366_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord367_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord368_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord369_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord370_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord371_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord372_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord373_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord374_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord375_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord376_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord377_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord378_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord379_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord380_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord381_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord382_covered
  · exact CertificateChecks.Batch105.c8FourActionRecord383_covered

theorem c8FourActionChunk5_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk5[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch105.c8FourActionRecord320_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord321_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord322_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord323_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord324_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord325_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord326_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord327_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord328_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord329_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord330_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord331_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord332_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord333_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord334_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord335_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord336_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord337_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord338_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord339_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord340_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord341_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord342_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord343_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord344_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord345_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord346_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord347_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord348_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord349_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord350_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord351_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord352_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord353_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord354_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord355_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord356_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord357_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord358_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord359_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord360_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord361_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord362_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord363_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord364_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord365_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord366_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord367_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord368_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord369_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord370_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord371_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord372_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord373_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord374_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord375_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord376_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord377_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord378_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord379_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord380_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord381_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord382_bounded
  · exact CertificateChecks.Batch105.c8FourActionRecord383_bounded

end CFSG.LargeEvenClassification.Helpers
