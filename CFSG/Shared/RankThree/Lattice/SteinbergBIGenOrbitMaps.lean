module

public import CFSG.RankThree.Lattice.SteinbergBIGenFixedRootData
import CFSG.RankThree.Lattice.SteinbergBIGenOrbitMaps

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.RankThree.Lattice
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {τ : Tag} {p₀ : ℕ} [Fact p₀.Prime] {k : Type} [Field k] [CharP k p₀] [IsAlgClosed k] {M : Type} [CommGroup M] (D : GenFixedRootDatum τ p₀ k M)

public theorem orbitMap_of_orbitCard_one {O : Set (Fin τ.rank → ℤ)}
    (h1 : GenFixedRootDatum.orbitCard O = 1) (A : SL2 (D.orbitField O)) :
    D.orbitMap O A = rootSL2 τ k (GenFixedRootDatum.orbitRoot O)
      (Matrix.SpecialLinearGroup.map (D.orbitField O).subtype A) := by
  rw [D.orbitMap_eq_prod, h1, show List.range 1 = [0] from rfl, List.map_singleton,
    List.prod_singleton, D.orbitFactor_apply, D.orbitVec_zero, mul_zero, iterateFrobenius_zero]
  congr 1

end CFSG.HardMathSupport.Timmesfeld.LangTorus
