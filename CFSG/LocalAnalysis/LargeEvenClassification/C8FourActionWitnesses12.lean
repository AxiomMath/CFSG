module

public import Certificates.Certificate100


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk12_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk12[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch100.c8FourActionRecord768_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord769_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord770_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord771_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord772_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord773_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord774_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord775_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord776_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord777_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord778_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord779_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord780_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord781_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord782_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord783_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord784_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord785_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord786_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord787_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord788_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord789_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord790_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord791_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord792_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord793_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord794_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord795_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord796_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord797_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord798_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord799_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord800_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord801_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord802_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord803_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord804_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord805_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord806_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord807_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord808_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord809_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord810_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord811_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord812_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord813_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord814_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord815_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord816_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord817_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord818_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord819_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord820_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord821_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord822_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord823_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord824_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord825_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord826_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord827_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord828_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord829_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord830_covered
  · exact CertificateChecks.Batch100.c8FourActionRecord831_covered

theorem c8FourActionChunk12_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk12[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch100.c8FourActionRecord768_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord769_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord770_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord771_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord772_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord773_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord774_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord775_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord776_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord777_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord778_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord779_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord780_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord781_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord782_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord783_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord784_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord785_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord786_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord787_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord788_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord789_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord790_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord791_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord792_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord793_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord794_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord795_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord796_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord797_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord798_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord799_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord800_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord801_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord802_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord803_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord804_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord805_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord806_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord807_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord808_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord809_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord810_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord811_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord812_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord813_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord814_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord815_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord816_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord817_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord818_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord819_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord820_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord821_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord822_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord823_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord824_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord825_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord826_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord827_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord828_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord829_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord830_bounded
  · exact CertificateChecks.Batch100.c8FourActionRecord831_bounded

end CFSG.LargeEvenClassification.Helpers
