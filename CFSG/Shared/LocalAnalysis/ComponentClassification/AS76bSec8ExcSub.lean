module

public import CFSG.LocalAnalysis.ComponentClassification.AS76bSec8ExcDefs
import CFSG.LocalAnalysis.ComponentClassification.AS76bSec8ExcSub
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.ComponentClassification.RankTwoExceptional.E6Sec8
open Subgroup
open CFSG.ComponentClassification.RankTwoExceptional.Exc
open CFSG.ComponentClassification.AS76b
open scoped commutatorElement
variable {C : Type*} [Group C]

public theorem residualMem_conj_of {x : C} {P : Subgroup C} (hP : IsPGroup 2 P)
    (hPx : P ≤ Subgroup.closure {c | c * x = x * c ∧ Odd (orderOf c)}) (hx : x ∈ ⁅P, P⁆)
    (g : C) :
    ResidualMem (g * x * g⁻¹) := by
  have hg : g * x * g⁻¹ = MulAut.conj g x := (MulAut.conj_apply g x).symm
  rw [hg]
  have h1 : Subgroup.closure {c : C | c * MulAut.conj g x = MulAut.conj g x * c ∧
      Odd (orderOf c)} ≤
      oUpperTwo (cent (MulAut.conj g x)) :=
    closure_mono fun c hc => ⟨mem_centralizer_singleton_iff.2 hc.1, hc.2⟩
  have hP' := (map_mono hPx).trans (map_closure_odd_le (MulAut.conj g) x)
  refine commutator_le_admResidual_of_isPGroup (hP'.trans (h1.trans le_sup_left))
    (hP.map _) ?_
  rw [← map_commutator]
  exact mem_map_of_mem _ hx

end CFSG.ComponentClassification.RankTwoExceptional.E6Sec8
