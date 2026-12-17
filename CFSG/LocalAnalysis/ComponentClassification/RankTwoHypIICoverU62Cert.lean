module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoHypIICoverU62
import Certificates.Kernel.U62Pair.Glue

public section

namespace CFSG.ComponentClassification.RankTwoHypIICover.U62

open Subgroup CFSG.ComponentClassification

theorem hypII_of_psu_six_two
    {A : Type} [Group A] (hA : commutator A = ⊤)
    (h : CFSG.Assembly.LowTwoRank.StatedClassicalModel (A ⧸ center A) .PSU 6 2 1) :
    AS76b.HypII A :=
  hypII_of_psu_six_two_of_facts CertificateChecks.KernelU62P.facts hA h

end CFSG.ComponentClassification.RankTwoHypIICover.U62
