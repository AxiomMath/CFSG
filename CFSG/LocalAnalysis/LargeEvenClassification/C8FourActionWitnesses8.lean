module

public import Certificates.Certificate108


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk8_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk8[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch108.c8FourActionRecord512_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord513_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord514_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord515_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord516_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord517_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord518_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord519_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord520_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord521_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord522_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord523_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord524_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord525_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord526_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord527_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord528_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord529_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord530_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord531_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord532_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord533_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord534_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord535_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord536_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord537_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord538_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord539_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord540_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord541_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord542_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord543_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord544_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord545_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord546_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord547_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord548_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord549_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord550_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord551_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord552_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord553_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord554_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord555_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord556_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord557_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord558_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord559_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord560_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord561_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord562_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord563_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord564_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord565_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord566_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord567_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord568_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord569_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord570_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord571_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord572_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord573_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord574_covered
  · exact CertificateChecks.Batch108.c8FourActionRecord575_covered

theorem c8FourActionChunk8_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk8[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch108.c8FourActionRecord512_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord513_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord514_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord515_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord516_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord517_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord518_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord519_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord520_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord521_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord522_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord523_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord524_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord525_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord526_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord527_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord528_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord529_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord530_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord531_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord532_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord533_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord534_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord535_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord536_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord537_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord538_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord539_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord540_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord541_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord542_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord543_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord544_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord545_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord546_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord547_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord548_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord549_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord550_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord551_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord552_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord553_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord554_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord555_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord556_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord557_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord558_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord559_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord560_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord561_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord562_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord563_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord564_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord565_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord566_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord567_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord568_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord569_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord570_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord571_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord572_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord573_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord574_bounded
  · exact CertificateChecks.Batch108.c8FourActionRecord575_bounded

end CFSG.LargeEvenClassification.Helpers
