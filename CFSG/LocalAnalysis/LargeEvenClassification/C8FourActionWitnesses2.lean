module

public import Certificates.Certificate102


public section

namespace CFSG.LargeEvenClassification.Helpers

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem c8FourActionChunk2_covered (j : Fin 64) :
    c8FourActionCovered (c8FourRecordChunk2[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch102.c8FourActionRecord128_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord129_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord130_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord131_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord132_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord133_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord134_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord135_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord136_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord137_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord138_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord139_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord140_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord141_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord142_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord143_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord144_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord145_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord146_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord147_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord148_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord149_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord150_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord151_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord152_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord153_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord154_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord155_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord156_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord157_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord158_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord159_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord160_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord161_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord162_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord163_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord164_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord165_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord166_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord167_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord168_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord169_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord170_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord171_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord172_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord173_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord174_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord175_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord176_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord177_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord178_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord179_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord180_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord181_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord182_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord183_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord184_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord185_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord186_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord187_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord188_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord189_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord190_covered
  · exact CertificateChecks.Batch102.c8FourActionRecord191_covered

theorem c8FourActionChunk2_bounded (j : Fin 64) :
    c8FourActionBounded (c8FourRecordChunk2[j.val]!) := by
  fin_cases j
  · exact CertificateChecks.Batch102.c8FourActionRecord128_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord129_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord130_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord131_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord132_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord133_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord134_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord135_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord136_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord137_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord138_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord139_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord140_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord141_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord142_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord143_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord144_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord145_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord146_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord147_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord148_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord149_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord150_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord151_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord152_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord153_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord154_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord155_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord156_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord157_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord158_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord159_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord160_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord161_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord162_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord163_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord164_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord165_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord166_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord167_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord168_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord169_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord170_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord171_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord172_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord173_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord174_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord175_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord176_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord177_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord178_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord179_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord180_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord181_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord182_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord183_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord184_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord185_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord186_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord187_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord188_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord189_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord190_bounded
  · exact CertificateChecks.Batch102.c8FourActionRecord191_bounded

end CFSG.LargeEvenClassification.Helpers
