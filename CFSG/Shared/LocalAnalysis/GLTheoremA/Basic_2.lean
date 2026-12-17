module

public import CFSG.LocalAnalysis.GLTheoremA.Basic
import CFSG.LocalAnalysis.GLTheoremB.BaseCase

namespace CFSG.LocalAnalysis.GLTheoremA.L62
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem glaPPrimeCoreOf_le_centModSubgroup (p : ℕ) (K : Subgroup G) :
    GLAPPrimeCoreOf p K ≤ centModSubgroup p K := by
  intro o ho
  have hoK : o ∈ K := Subgroup.map_subtype_le _ ho
  refine ⟨Subgroup.le_normalizer hoK, fun l hl => ?_⟩
  rw [commutatorElement_def]
  have : l * o * l⁻¹ ∈ GLAPPrimeCoreOf p K :=
    (Subgroup.mem_normalizer_iff.1 (le_normalizer_glaPPrimeCoreOf p K hl) o).1 ho
  exact (GLAPPrimeCoreOf p K).mul_mem this ((GLAPPrimeCoreOf p K).inv_mem ho)

end CFSG.LocalAnalysis.GLTheoremA.L62
