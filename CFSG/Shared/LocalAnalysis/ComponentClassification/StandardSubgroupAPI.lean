module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.ComponentClassification.StandardSubgroupAPI

namespace CFSG.ComponentClassification.GrSLit.HeKN
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem centralizer_le_normalizer {L : Subgroup X} (hstd : IsStandardSubgroup L) {c : X}
    (hc : c ∈ centralizer (L : Set X)) (hc2 : orderOf c = 2) :
    centralizer ({c} : Set X) ≤ normalizer (L : Set X) :=
  fun _ hy => CFSG.Open.standardComponentIsStandard.mem_normalizer_of_commute
    (CFSG.IsStandardSubgroup.standardComponentIsStandard hstd) hc hc2
    (mem_centralizer_singleton_iff.1 hy)

end CFSG.ComponentClassification.GrSLit.HeKN

namespace CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.SteinbergCF

public theorem not_normal_of_isStandardSubgroup {G : Type} [Group G] [Finite G] (hGs : IsSimpleGroup G)
    (hGn : ∃ x y : G, x * y ≠ y * x) {L : Subgroup G}
    (hL : CFSG.Assembly.ComponentType.IsStandardSubgroup L) : ¬ L.Normal :=
  CFSG.Open.standardComponentIsStandard.not_normal hL hGs hGn

end CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.SteinbergCF
