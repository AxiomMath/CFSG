module

public import CFSG.Monster.Existence.StdOdd.Cert.CentFactsSound
public import Certificates.Certificate6031

public section

namespace CFSG.Monster.Existence.StdOdd.Cert

theorem card_centralizer_rep5 :
    Nat.card (Subgroup.centralizer ({rep5} : Set Rgrp)) = 100800 :=
  card_centralizer_of_centFacts orderOf_rep5 Certificates.certificate6031

end CFSG.Monster.Existence.StdOdd.Cert
