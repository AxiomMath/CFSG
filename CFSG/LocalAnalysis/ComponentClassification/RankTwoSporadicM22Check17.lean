module

public import Certificates.Certificate8042

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.M22

open CFSG.ComponentClassification.RankTwoSporadic.Cert CFSG.KC.Census CFSG.Monster.B.TwoA

theorem m22_yCensus17_cert :
    YCensus17 P0in (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := Certificates.certificate8042
  exact m22_yCensus17W2 h

end CFSG.ComponentClassification.RankTwoSporadic.M22
