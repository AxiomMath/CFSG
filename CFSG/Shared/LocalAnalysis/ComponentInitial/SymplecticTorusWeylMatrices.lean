module

public import CFSG.LocalAnalysis.ComponentInitial.LinearPairedSymplectic
public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusWeylMatrices

namespace CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open Matrix
open Module
open Submodule
open CFSG.Assembly.LowTwoRank
open SymplecticTorusWeyl
variable {r : ℕ} {K : Type} [Field K]

public theorem pairedSympForm_mulVec (g : StatedSp r K) (u v : Fin r ⊕ Fin r → K) :
    pairedSympForm K r
      (((g : GL (Fin r ⊕ Fin r) K) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) *ᵥ u)
      (((g : GL (Fin r ⊕ Fin r) K) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) *ᵥ v) =
      pairedSympForm K r u v := by
  have hg := mem_statedSp_iff.mp g.2
  set M := ((g : GL (Fin r ⊕ Fin r) K) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)
  simp only [pairedSympForm, toBilin'_apply']
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, hg,
    ← dotProduct_mulVec]

end CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
