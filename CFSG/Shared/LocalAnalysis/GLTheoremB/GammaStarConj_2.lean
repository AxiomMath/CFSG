module

public import CFSG.LocalAnalysis.GLTheoremA.P55.Inputs
public import CFSG.LocalAnalysis.GLTheoremB.GammaStarConj

namespace CFSG.LocalAnalysis.GLTheoremA.P55
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barX_oPPrimeP (p : ℕ) (X : Subgroup G) :
    barX p X (oPPrimeP p X) = CFSG.pCore p (↥X ⧸ GLAPPrimeCore p ↥X) := by
  have hJg : (oPPrimeP p X).subgroupOf X =
      (CFSG.pCore p (↥X ⧸ GLAPPrimeCore p ↥X)).comap (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective _
  show ((oPPrimeP p X).subgroupOf X).map (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) = _
  rw [hJg]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

end CFSG.LocalAnalysis.GLTheoremA.P55
