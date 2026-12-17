module

public import CFSG.LocalAnalysis.ComponentClassification.AschbacherTightEmbeddingData
import CFSG.LocalAnalysis.ComponentClassification.TightEmbeddingConjugate

namespace CFSG.CGT.PushingUpLit.LIT.Foote
open CFSG
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem tightlyEmbedded_conj {B : Subgroup G} (h : TightlyEmbedded B) (g : G) :
    TightlyEmbedded (rightConjugate B g) :=
  StandardSubgroupAPI.tightlyEmbedded_rightConjugate h g

end CFSG.CGT.PushingUpLit.LIT.Foote

namespace CFSG.CGT.PushingUpLit.LIT.Foote
open CFSG
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem tightlyEmbedded_inf_subgroupOf {B H : Subgroup G} (hB : TightlyEmbedded B)
    (heven : Even (Nat.card ↥(B ⊓ H))) : TightlyEmbedded ((B ⊓ H).subgroupOf H) :=
  StandardSubgroupAPI.tightlyEmbedded_inf_subgroupOf hB heven

end CFSG.CGT.PushingUpLit.LIT.Foote
