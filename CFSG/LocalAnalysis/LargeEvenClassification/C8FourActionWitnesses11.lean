module

public import Certificates.Certificate99


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk11_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk11[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch99.c8FourActionRecord704_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord705_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord706_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord707_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord708_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord709_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord710_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord711_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord712_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord713_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord714_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord715_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord716_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord717_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord718_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord719_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord720_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord721_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord722_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord723_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord724_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord725_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord726_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord727_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord728_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord729_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord730_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord731_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord732_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord733_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord734_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord735_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord736_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord737_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord738_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord739_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord740_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord741_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord742_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord743_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord744_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord745_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord746_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord747_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord748_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord749_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord750_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord751_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord752_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord753_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord754_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord755_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord756_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord757_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord758_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord759_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord760_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord761_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord762_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord763_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord764_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord765_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord766_covered
  · exact CertificateChecks.Batch99.c8FourActionRecord767_covered

theorem c8FourActionChunk11_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk11[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch99.c8FourActionRecord704_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord705_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord706_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord707_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord708_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord709_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord710_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord711_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord712_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord713_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord714_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord715_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord716_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord717_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord718_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord719_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord720_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord721_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord722_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord723_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord724_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord725_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord726_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord727_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord728_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord729_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord730_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord731_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord732_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord733_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord734_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord735_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord736_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord737_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord738_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord739_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord740_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord741_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord742_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord743_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord744_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord745_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord746_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord747_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord748_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord749_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord750_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord751_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord752_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord753_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord754_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord755_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord756_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord757_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord758_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord759_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord760_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord761_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord762_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord763_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord764_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord765_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord766_bounded
  · exact CertificateChecks.Batch99.c8FourActionRecord767_bounded

end CFSG.LargeEvenClassification.Helpers
