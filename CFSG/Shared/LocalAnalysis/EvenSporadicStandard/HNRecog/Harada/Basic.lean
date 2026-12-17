module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Harada.Basic

namespace CFSG.EvenSporadicStandard.HNRecog.Harada
open CFSG.EvenSporadicStandard.HNRecog.HaradaLA
variable {G : Type} [Group G] {ι : Elem2 6 →* G}

public lemma coordElt_injective (hι : Function.Injective ι) :
    Function.Injective (coordElt ι) := by
  intro u v huv
  have h : Multiplicative.ofAdd u = Multiplicative.ofAdd v := hι huv
  simpa using congrArg Multiplicative.toAdd h

end CFSG.EvenSporadicStandard.HNRecog.Harada
