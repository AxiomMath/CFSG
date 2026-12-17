module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace CFSG.AGLEmbedding.R3

public theorem fsum_eq (N : ℕ) (f : Fin N → ℤ) : fsum N f = ∑ i, f i := (Fin.sum_univ_def f).symm

end CFSG.AGLEmbedding.R3
