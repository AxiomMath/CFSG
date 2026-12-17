module

public import CFSG.Monster.Existence.StdOdd.Cert.CentFactsSound
public import Certificates.Certificate6028

public section

namespace CFSG.Monster.Existence.StdOdd.Cert

theorem card_centralizer_rep13 :
    Nat.card (Subgroup.centralizer ({rep13} : Set Rgrp)) = 13 :=
  card_centralizer_of_centFacts orderOf_rep13 Certificates.certificate6028

end CFSG.Monster.Existence.StdOdd.Cert
