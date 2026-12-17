module

public import CFSG.RankThree.Co2.WFacts
import Certificates.Kernel.Co2Cen.Facts110

namespace CertificateChecks.KernelSpor.Co2Cen
open CFSG.RankThree.Co2

public theorem wFacts : WFacts where
  comm _ hx _ hy := w_comm hx hy
  sq _ hx := w_sq hx
  card := card_W
  cases _ hx := w_cases hx
  card_typeAB := card_typeAB
  closed _ hx hc ht := mem_W_of_type hx hc ht
  le := W_le_P1
  center hc _ hx hz := center_P1 hc hx hz
  cent := card_cent_W
  odd3 := odd_facts.1
  odd7 := odd_facts.2

end CertificateChecks.KernelSpor.Co2Cen
