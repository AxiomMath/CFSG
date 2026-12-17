module

public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Defs
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8.ActionAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open Heis
set_option linter.unusedSectionVars false

public theorem add_mem_Deg1 {γ μ : Fin Tag.E8.rank → ℤ} (hγ0 : γ 7 = 0) (hμ1 : μ 7 = 1)
    (h : IsRoot .E8 (γ + μ)) : γ + μ ∈ Deg1 .E8 :=
  ⟨h, show (γ + μ) 7 = 1 by simp [hγ0, hμ1]⟩

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8.ActionAux
