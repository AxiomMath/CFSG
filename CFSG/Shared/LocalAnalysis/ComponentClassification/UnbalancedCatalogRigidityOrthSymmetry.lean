module

public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogRigidityOrthSymmetry
import CFSG.Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace CFSG.OddTranspositions.PartFour
open Matrix
open Module
open QuadraticMap
open CFSG.ComponentClassification.UnbalancedCatalog
variable {K : Type} [Field K] [CharP K 2] {m : ℕ} {Q : QuadraticForm K (Fin m → K)}

public theorem commute_symmetryGL_iff (hQ : Q.polarBilin.Nondegenerate) {x y : Fin m → K}
    (hx : Q x = 1) (hy : Q y = 1) :
    Commute (symmetryGL Q x) (symmetryGL Q y) ↔ polar Q x y = 0 := by
  have h1 : Commute (symmetryGL Q x) (symmetryGL Q y) ↔
      symmetryGL Q x ∈ Subgroup.centralizer {symmetryGL Q y} :=
    Subgroup.mem_centralizer_singleton_iff.symm
  rw [h1, mem_centralizer_symmetryGL_iff hQ hy (symmetryGL_mem Q x),
    symmetryGL_mulVec_of_charTwo hx, add_eq_left, smul_eq_zero]
  simp [ne_zero_of_map_eq_one' hx]

end CFSG.OddTranspositions.PartFour
