module

public import CFSG.RankThree.Lattice.SteinbergBIGenFixedRootData
import CFSG.RankThree.Lattice.SteinbergBIGenPerfect

namespace CFSG.HardMathSupport.Dickson.Sec6.Up34Chev2
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.RankThree.Lattice
variable {τ : Tag} {p₀ : ℕ} [Fact p₀.Prime] {k : Type} [Field k] [CharP k p₀] [IsAlgClosed k] {M : Type} [CommGroup M] (D : GenFixedRootDatum τ p₀ k M)

public theorem orbitX_card_one {O : Set (Fin τ.rank → ℤ)} (h1 : GenFixedRootDatum.orbitCard O = 1)
    (c : D.orbitField O) :
    D.orbitX O c = rootSL2 τ k (GenFixedRootDatum.orbitRoot O)
      (CFSG.LieType.Chevalley.uSL (c : k)) := by
  rw [GenFixedRootDatum.orbitX, D.orbitMap_eq_prod, h1]
  simp [D.orbitFactor_uSL, GenFixedRootDatum.orbitVec_zero]

end CFSG.HardMathSupport.Dickson.Sec6.Up34Chev2
