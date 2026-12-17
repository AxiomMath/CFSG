module

public import CFSG.Monster.Existence.StdOdd.Cert.CentFactsSound
public import Certificates.Certificate6030

public section

namespace CFSG.Monster.Existence.StdOdd.Cert

theorem card_centralizer_rep19 :
    Nat.card (Subgroup.centralizer ({rep19} : Set Rgrp)) = 19 :=
  card_centralizer_of_centFacts orderOf_rep19 Certificates.certificate6030

end CFSG.Monster.Existence.StdOdd.Cert
