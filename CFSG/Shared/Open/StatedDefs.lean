module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureHeis.CrossDefs
public import CFSG.Open.StatedDefs

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
open CFSG.Open

public theorem diagGL_mem_scalars {L : Type} [Field L] {n : ℕ} {u : Fin n → Lˣ}
    (h : diagGL n u ∈ StatedScalars (Fin n) L) : ∃ s : Lˣ, ∀ i, u i = s := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun i => ?_⟩
  have := congrArg (fun g : GL (Fin n) L => (g : Matrix (Fin n) (Fin n) L) i i) hs
  simp [coe_diagGL, Matrix.GeneralLinearGroup.coe_scalar] at this
  exact Units.ext this.symm

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
