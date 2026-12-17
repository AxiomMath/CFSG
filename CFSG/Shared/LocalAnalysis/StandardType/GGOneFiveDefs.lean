module

public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix

namespace CFSG.StandardType

public theorem ggIsWeylMatrix_E7 : GGIsWeylMatrix CoxeterMatrix.E₇ :=
  Or.inr (Or.inr (Or.inl ⟨Equiv.refl (Fin 7), (ggBCDE_reindex_refl _).symm⟩))

end CFSG.StandardType

namespace CFSG.TwoNodeSmall

public theorem pws_ggIsWeylMatrix_A (n : ℕ) (hn : 1 ≤ n) :
    CFSG.StandardType.GGIsWeylMatrix (CoxeterMatrix.A n) :=
  Or.inl ⟨n, Equiv.refl (Fin n), hn, Or.inl (pws_reindex_refl _).symm⟩

end CFSG.TwoNodeSmall
