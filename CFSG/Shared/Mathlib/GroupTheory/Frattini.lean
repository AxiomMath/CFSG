module

public import Mathlib.GroupTheory.Frattini

namespace CFSG.LocalAnalysis.GLTheoremA.S2019.Three

public theorem frattini_ne_top {P : Type*} [Group P] [Finite P] [Nontrivial P] : frattini P ≠ ⊤ := by
  intro h
  have := frattini_nongenerating (K := (⊥ : Subgroup P)) (by rw [h, sup_top_eq])
  exact bot_ne_top this

end CFSG.LocalAnalysis.GLTheoremA.S2019.Three
