module

public import CFSG.Foundations.Catalog
public import CFSG.Open.Defs

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V]

omit [CommGroup V] [Finite V] in
public theorem openIsKGroup_of_isKGroup {X : Type} [Group X] (h : CFSG.IsKGroup X) :
    CFSG.Open.IsKGroup X := fun K L _ _ hsimple _ => h K (L.subgroupOf K) hsimple

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.AGLEmbeddingD2.McLaughlin

public theorem cfsgIsKGroup_of_open {X : Type} [Group X] [Finite X] (hX : Open.IsKGroup X) :
    CFSG.IsKGroup X :=
  CFSG.KCore.KGroupNonab.kGroupAllSimple CFSG.Assembly.inCatalog_isoInvariant
    CFSG.Assembly.inCatalog_containsAbelianSimple hX

end CFSG.AGLEmbeddingD2.McLaughlin
