module

public import Certificates.Certificate109


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk9_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk9[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch109.c8FourActionRecord576_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord577_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord578_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord579_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord580_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord581_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord582_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord583_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord584_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord585_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord586_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord587_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord588_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord589_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord590_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord591_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord592_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord593_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord594_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord595_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord596_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord597_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord598_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord599_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord600_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord601_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord602_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord603_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord604_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord605_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord606_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord607_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord608_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord609_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord610_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord611_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord612_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord613_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord614_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord615_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord616_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord617_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord618_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord619_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord620_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord621_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord622_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord623_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord624_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord625_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord626_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord627_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord628_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord629_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord630_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord631_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord632_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord633_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord634_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord635_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord636_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord637_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord638_covered
  · exact CertificateChecks.Batch109.c8FourActionRecord639_covered

theorem c8FourActionChunk9_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk9[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch109.c8FourActionRecord576_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord577_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord578_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord579_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord580_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord581_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord582_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord583_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord584_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord585_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord586_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord587_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord588_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord589_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord590_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord591_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord592_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord593_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord594_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord595_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord596_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord597_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord598_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord599_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord600_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord601_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord602_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord603_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord604_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord605_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord606_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord607_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord608_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord609_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord610_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord611_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord612_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord613_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord614_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord615_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord616_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord617_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord618_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord619_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord620_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord621_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord622_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord623_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord624_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord625_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord626_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord627_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord628_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord629_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord630_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord631_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord632_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord633_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord634_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord635_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord636_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord637_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord638_bounded
  · exact CertificateChecks.Batch109.c8FourActionRecord639_bounded

end CFSG.LargeEvenClassification.Helpers
