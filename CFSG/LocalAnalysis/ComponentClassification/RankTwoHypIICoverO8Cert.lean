module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoHypIICoverO8
import Certificates.Kernel.O8Pair.Glue

public section

namespace CFSG.ComponentClassification.RankTwoHypIICover.O8

open Subgroup CFSG.ComponentClassification

theorem hypII_of_pomegaPlus_four_two
    {A : Type} [Group A] (hA : commutator A = ⊤)
    (h : CFSG.Assembly.LowTwoRank.StatedClassicalModel (A ⧸ center A) .POmegaPlus 4 2 1) :
    AS76b.HypII A :=
  hypII_of_pomegaPlus_four_two_of_facts CertificateChecks.KernelO8P.facts hA h

end CFSG.ComponentClassification.RankTwoHypIICover.O8
