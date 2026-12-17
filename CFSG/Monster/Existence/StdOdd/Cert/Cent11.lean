module

public import CFSG.Monster.Existence.StdOdd.Cert.CentFactsSound
public import Certificates.Certificate6027

public section

namespace CFSG.Monster.Existence.StdOdd.Cert

theorem card_centralizer_rep11 :
    Nat.card (Subgroup.centralizer ({rep11} : Set Rgrp)) = 66 :=
  card_centralizer_of_centFacts orderOf_rep11 Certificates.certificate6027

end CFSG.Monster.Existence.StdOdd.Cert
