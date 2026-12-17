module

public import Certificates.Certificate98


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk10_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk10[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch98.c8FourActionRecord640_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord641_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord642_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord643_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord644_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord645_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord646_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord647_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord648_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord649_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord650_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord651_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord652_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord653_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord654_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord655_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord656_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord657_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord658_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord659_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord660_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord661_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord662_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord663_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord664_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord665_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord666_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord667_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord668_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord669_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord670_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord671_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord672_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord673_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord674_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord675_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord676_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord677_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord678_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord679_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord680_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord681_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord682_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord683_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord684_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord685_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord686_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord687_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord688_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord689_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord690_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord691_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord692_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord693_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord694_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord695_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord696_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord697_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord698_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord699_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord700_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord701_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord702_covered
  · exact CertificateChecks.Batch98.c8FourActionRecord703_covered

theorem c8FourActionChunk10_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk10[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch98.c8FourActionRecord640_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord641_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord642_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord643_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord644_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord645_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord646_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord647_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord648_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord649_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord650_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord651_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord652_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord653_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord654_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord655_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord656_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord657_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord658_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord659_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord660_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord661_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord662_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord663_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord664_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord665_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord666_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord667_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord668_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord669_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord670_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord671_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord672_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord673_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord674_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord675_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord676_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord677_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord678_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord679_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord680_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord681_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord682_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord683_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord684_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord685_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord686_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord687_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord688_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord689_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord690_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord691_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord692_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord693_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord694_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord695_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord696_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord697_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord698_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord699_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord700_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord701_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord702_bounded
  · exact CertificateChecks.Batch98.c8FourActionRecord703_bounded

end CFSG.LargeEvenClassification.Helpers
