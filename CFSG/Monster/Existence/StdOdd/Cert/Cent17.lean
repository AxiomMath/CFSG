module

public import CFSG.Monster.Existence.StdOdd.Cert.CentFactsSound
public import Certificates.Certificate6029

public section

namespace CFSG.Monster.Existence.StdOdd.Cert

theorem card_centralizer_rep17 :
    Nat.card (Subgroup.centralizer ({rep17} : Set Rgrp)) = 17 :=
  card_centralizer_of_centFacts orderOf_rep17 Certificates.certificate6029

end CFSG.Monster.Existence.StdOdd.Cert
