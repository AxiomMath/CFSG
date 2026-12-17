module

public import CFSG.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
import CFSG.Sporadic.Co2Schreier.Model
import CFSG.Sporadic.Schreier.Co1CatalogSchreier

namespace CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.ComponentClassification.SporadicSchreierDispatch

public theorem sporadicSchreierCase_Co2 : SporadicSchreierCase .Co2 :=
  sporadicSchreierCase_of_outer Sporadic.Co2Schreier.AT_Co2_Schreier

end CFSG.ComponentClassification.CatalogSchreierCases

namespace CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.ComponentClassification.SporadicSchreierDispatch

public theorem sporadicSchreierCase_Co1 : SporadicSchreierCase .Co1 := by
  obtain ⟨-, hfin, hp, -⟩ := Sporadic.Co1Schreier.catalog_schreier_of_inputs.{0}
    fun K _ e => Sporadic.Co2Schreier.AT_Co2_model_Schreier K e
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hp.isNilpotent
  exact sporadicSchreierCase_of_outer (Group.IsNilpotent.to_isSolvable (h := this))

end CFSG.ComponentClassification.CatalogSchreierCases
