module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeBasicBase
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A134Final
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A3Native36
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A3Native38
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A3Native39
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporAutMain
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporSchreier
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1J4OutFinal
import CFSG.Quasithin.Background.KnownMultTypes

namespace CFSG.QuasithinUnique.Vol2Native

public theorem a39ForSQTKCat_proved
    : A39ForSQTKCat := by
  have : Finite (CFSG.Blueprint.NativeSporadic.Carrier .J4) :=
    CFSG.Sporadic.J4.fam_j4_simplicity.1
  have : Finite (MulAut (CFSG.Blueprint.NativeSporadic.Carrier .J4)) :=
    Finite.of_injective (fun α : MulAut (CFSG.Blueprint.NativeSporadic.Carrier .J4) =>
      (α : CFSG.Blueprint.NativeSporadic.Carrier .J4 → CFSG.Blueprint.NativeSporadic.Carrier .J4))
      DFunLike.coe_injective
  have : Finite (CFSG.ComponentClassification.OuterAutomorphisms.Outer
      (CFSG.Blueprint.NativeSporadic.Carrier .J4)) :=
    Finite.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have hJ4 : Ch1.J4OutOdd := Setup.X1.j4OuterOdd
  exact a39ForSQTKCat_of_facts
    (schreierFactListCat_of_J4
      (CFSG.ComponentClassification.SporadicSchreierDispatch.sporadicSchreierCase_of_outer
        (CFSG.FeitThompson.isSolvable_of_odd_natCard _ hJ4)))
    a36CoreForSQTKCat_proved a37ForSQTKCat_proved
    (a38ForSQTKCat_of_facts CFSG.Quasithin.mult2Fact a134SQTKFactCat a36CoreForSQTKCat_proved
      a37ForSQTKCat_proved)

end CFSG.QuasithinUnique.Vol2Native
