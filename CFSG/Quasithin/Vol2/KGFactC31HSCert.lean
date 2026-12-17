module

public import Certificates.Certificate7219
public import Certificates.Certificate7220

public section

namespace CFSG.Quasithin.KGC31.HS

open CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Native CFSG.Sporadic.Th.Native
  CFSG.Quasithin.KGC31.Native CFSG.RankThree.Native

theorem c_permA :
    permOK (hs100Arr 0) = true :=
  Certificates.certificate7219.1

theorem c_permB :
    permOK (hs100Arr 1) = true :=
  Certificates.certificate7219.2.1

theorem c_line0 :
    permOK hs100FiveLines[0]! = true :=
  Certificates.certificate7219.2.2.1

theorem c_line2 :
    permOK hs100FiveLines[2]! = true :=
  Certificates.certificate7219.2.2.2.1

theorem c_line23 :
    permOK hs100FiveLines[23]! = true :=
  Certificates.certificate7219.2.2.2.2.1

theorem c_invA :
    invOK 100 aT (invT 100 aT) = true :=
  Certificates.certificate7219.2.2.2.2.2.1

theorem c_invB :
    invOK 100 bT (invT 100 bT) = true :=
  Certificates.certificate7219.2.2.2.2.2.2.1

theorem c_ord7 :
    ordTest 100 7 x7T = true :=
  Certificates.certificate7219.2.2.2.2.2.2.2.1

theorem c_ord11 :
    ordTest 100 11 x11T = true :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.1

theorem c_caCheck :
    caChain.check = true :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_caOrder :
    caChain.orderCertificate = 7680 :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_crCheck :
    crChain.check = true :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_crOrder :
    crChain.orderCertificate = 2880 :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_t0Check :
    t0Chain.check = true :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_t0Order :
    t0Chain.orderCertificate = 512 :=
  Certificates.certificate7219.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_m16Check :
    m16Chain.check = true :=
  Certificates.certificate7220.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_m16Order :
    m16Chain.orderCertificate = 5760 :=
  Certificates.certificate7220.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_n8Check :
    n8Chain.check = true :=
  Certificates.certificate7220.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_n8Order :
    n8Chain.orderCertificate = 10752 :=
  Certificates.certificate7220.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_qCheck :
    qChain.check = true :=
  Certificates.certificate7220.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem c_qOrder :
    qChain.orderCertificate = 64 :=
  Certificates.certificate7220.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CFSG.Quasithin.KGC31.HS

end
