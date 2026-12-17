module

public import CFSG.RankThree.PartOne.KC.SymplecticFullCentralizerTransvection
import CFSG.RankThree.PartOne.CTP.SeitzSpClosure

namespace CFSG.LieType.SeitzGeneration
open CFSG.RankThree.PartOne.CTP
open CFSG.RankThree.PartOne.KCSpFull
open CFSG.RankThree.Classical
variable {r : ℕ} {K : Type} [Field K]

public theorem spTransvection_comm_of_form_eq_zero {w w' : Fin r ⊕ Fin r → K}
    (h : spForm r K w w' = 0) (t t' : K) :
    spTransvection w t * spTransvection w' t' = spTransvection w' t' * spTransvection w t := by
  refine commute_spTransvection (x := spTransvection w' t') (u := w) ?_ t
  rw [spEnd_spTransvection, h, mul_zero, zero_smul, add_zero]

end CFSG.LieType.SeitzGeneration
