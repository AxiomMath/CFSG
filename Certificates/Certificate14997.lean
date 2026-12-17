module

public import Certificates.Data.F4TwoSeitz

public section

open CFSG.RankThree.PartOne.SEITZX

namespace Certificates

set_option maxRecDepth 100000 in
public theorem f4_two_seitz_check : F4TwoSeitzCheck :=
  ⟨by decide +kernel, by decide +kernel⟩

end Certificates
