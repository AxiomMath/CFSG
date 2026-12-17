module

public import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockOrthMinusCuts
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailStabilizerIndices

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
open CFSG.AGLEmbedding.LeviBlock
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open scoped Pointwise

public lemma stabilizer_tailFlag_one_eq_orthParab_I03 {K : Type} [Field K] {A : Type}
    [AddCommGroup A] [Module K A] {r : ℕ} (qA : QuadraticForm K A) :
    MulAction.stabilizer (orthElementaryGroup (quadTail r qA)) (tailFlag K A r 1) =
      orthParab r qA ![0, 1] := by
  ext x
  rw [mem_stabilizer_iff_map (Q := quadTail r qA), mem_orthParab, Fin.forall_fin_two]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, tailFlag_zero, Submodule.map_bot]
    · simpa using h
  · rintro ⟨-, h1⟩
    simpa using h1

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
