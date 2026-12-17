
module


public import CFSG.Sporadic.HeldB.InnerData
public import CFSG.Sporadic.HeldB.Common
public import CFSG.Sporadic.Schreier.MathieuOddCoreCentral
public meta import CFSG.Sporadic.HeldB.InnerData
public meta import CFSG.Sporadic.HeldB.Common
public meta import CFSG.Sporadic.Schreier.MathieuOddCoreCentral
public import CFSG.Sporadic.HeldB.InnerCheckInputs
public import Certificates.Certificate2114

public section

namespace CFSG.Sporadic.HeldB

open CFSG.Certificates CFSG.Sporadic.Schreier CFSG.Monster.B.Co2.Native CFSG.Certificates.Native
open CFSG.Sporadic.Schreier.Native CFSG.Sporadic.Th.Native

theorem heInner_X0 : heX0.check = true ∧ heX0.orderCertificate = 80640 ∧
    oddWitnessOK 240 315 (allTables heX0) = true :=
  Certificates.certificate2114.2.1

theorem heInner_X1 : heX1.check = true ∧ heX1.orderCertificate = 10752 ∧
    oddWitnessOK 42 21 (allTables heX1) = true :=
  Certificates.certificate2114.2.2

end CFSG.Sporadic.HeldB
