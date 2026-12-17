module

public import CFSG.LocalAnalysis.StandardType.GGLatDefs

namespace CFSG.StandardType

public lemma latChar_neg {N : ℕ} (p : ℕ) (f : Fin N → ZMod p) (α : Fin N → ℤ) :
    latChar p f (-α) = -latChar p f α := by
  simp only [latChar, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

end CFSG.StandardType
