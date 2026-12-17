module

public import CFSG.Monster.Existence.StdOdd.Cert.CentFactsSound
public import Certificates.Certificate6032

public section

namespace CFSG.Monster.Existence.StdOdd.Cert

theorem card_centralizer_rep7A :
    Nat.card (Subgroup.centralizer ({rep7A} : Set Rgrp)) = 141120 :=
  card_centralizer_of_centFacts orderOf_rep7A Certificates.certificate6032

end CFSG.Monster.Existence.StdOdd.Cert
