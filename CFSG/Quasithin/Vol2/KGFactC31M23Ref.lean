
module


public import Certificates.Certificate7210

public section

namespace CFSG.Quasithin.KGC31.M23

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Native
  CFSG.Quasithin.KGC31.Native _root_.Certificates

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Native
  CFSG.Quasithin.KGC31.Native _root_.Certificates

theorem c_eb_w :
    ebasisOK 23 wT = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_eb_duad :
    ebasisOK 23 tT = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_eb_e8 :
    ebasisOK 23 eT = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_eb_s :
    ebasisOK 23 sT = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_cent_w_count :
    cbT.countP (commAll 23 wT) = 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_cent_duad_count :
    cbT.countP (commAll 23 tT) = 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_cent_e8_count :
    cbT.countP (commAll 23 eT) = 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_cent_s_count :
    cbT.countP (commAll 23 sT) = 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_wChain_check :
    wChain.check = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_wChain_order :
    wChain.orderCertificate = 40320 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_tChain_check :
    tChain.check = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_tChain_order :
    tChain.orderCertificate = 960 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_eChain_check :
    eChain.check = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    Certificates.certificate7210
  exact h

theorem c_eChain_order :
    eChain.orderCertificate = 1344 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h,
    -⟩ :=
    Certificates.certificate7210
  exact h

end CFSG.Quasithin.KGC31.M23

end
