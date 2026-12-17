module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.GoldschmidtS146PPerf
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin.GoldS146P

open Subgroup CFSG.ComponentClassification.OuterAutomorphisms

theorem perfInLayer_mulAut (L : Type*) [Group L] [IsSimpleGroup L]
    (hnc : ∃ a b : L, a * b ≠ b * a) [Group.IsSolvable (Outer L)] : PerfInLayer (MulAut L) := by
  have hq : CFSG.IsQuasisimple L := (CFSG.LocalCores.isQuasisimple_of_isSimpleGroup hnc).1
  have e : L ≃* ↥(inner L) := MonoidHom.ofInjective (conj_injective_of_simple hnc)
  exact perfInLayer_of_quasisimple (inner L) (CFSG.LocalCores.isQuasisimple_of_mulEquiv e hq)

end CFSG.Quasithin.GoldS146P
