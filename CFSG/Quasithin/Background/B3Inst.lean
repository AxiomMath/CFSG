module

public import Certificates.Certificate8063

public section

namespace CFSG.Quasithin.B3

theorem propB32A_of {n : ℕ} {k : Mod} (hn : SQTKn n)
    (hA : CaseA n k) : PropB32A n k :=
  Certificates.certificate8063.1 n k hn hA

theorem propB32B5_of {n : ℕ} {k : Mod} (hn : SQTKn n)
    (hB : CaseB n k) (hexc : ¬ (n = 8 ∧ k = Mod.ut0)) : PropB32B5 n k :=
  Certificates.certificate8063.2.1 n k hn hB hexc

end CFSG.Quasithin.B3
