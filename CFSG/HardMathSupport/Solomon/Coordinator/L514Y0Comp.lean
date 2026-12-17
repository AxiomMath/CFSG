module

public import CFSG.HardMathSupport.Solomon.Coordinator.L3ALayer
public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.HardMathSupport.Solomon.LocalBalance.Components

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma510Ns
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512Ns
open scoped commutatorElement

theorem l514y0_comp_iff {Y : Type*} [Group Y] [Finite Y] {F S : Subgroup Y} (hSF : S ≤ F)
    (hcomm : ⁅F, F⁆ ≤ S) (hq : CFSG.Open.IsQuasisimple ↥S) (h3 : 3 ∣ Nat.card S) :
    ∀ J : Subgroup Y, GLAPComponent 3 F J ↔ J = S := by
  intro J
  constructor
  · intro hJ
    have hJF : J ≤ F := hJ.1
    have hperf := glaPComponent_perfect hJ
    have hJS : J ≤ S := by
      calc J = ⁅J, J⁆ := hperf.symm
        _ ≤ ⁅F, F⁆ := Subgroup.commutator_mono hJF hJF
        _ ≤ S := hcomm
    have hsn : IsSubnormal J S := Quasithin.A3.subnormal_of_le_of_le hJ.2.1 hJS hSF
    exact eq_of_isSubnormal_of_quasisimple hq hsn hperf (LocalAnalysis.GLTheoremA.cq_glaPComponent_ne_bot hJ)
  · rintro rfl
    exact LocalBalance.l28b_T3_component_of_normal Nat.prime_three hSF (normal_of_commutator_le hSF hcomm)
      (l514y0_glaPComponent_self hq h3)

end CFSG.HardMathSupport.Solomon.Coordinator
