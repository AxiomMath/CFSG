module

public import Certificates.Certificate2004

public section

namespace CFSG.Literature.ParrottTits

open CFSG.CosetTable CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2

theorem card_PG_le :
    Finite (PG 10 parrottWords) ∧ Nat.card (PG 10 parrottWords) ≤ 17971200 :=
  Certificates.certificate2004.1

end CFSG.Literature.ParrottTits
