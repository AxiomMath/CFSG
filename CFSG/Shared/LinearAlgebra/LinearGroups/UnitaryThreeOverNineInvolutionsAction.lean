module

public import CFSG.Open.StatedDefs
import CFSG.LinearAlgebra.LinearGroups.UnitaryThreeOverNineInvolutionsAction
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

namespace CFSG.Quasithin.H13.NQBlock
open Subgroup
open CFSG.LinearGroups.UnitaryThreeOverNine
open CFSG.Assembly.LowTwoRank

public theorem card_centralizer_of_orderOf_eq_two {F : Type} [Field F] (hF : Nat.card F = 9)
    {t : StatedSU 3 3 F} (ht : orderOf t = 2) :
    Nat.card (centralizer ({t} : Set (StatedSU 3 3 F))) = 96 := by
  have hU := unitaryFieldData_of_card hF
  let L₀ : NonisoLine F := ⟨F ∙ ![1, 0, 0], finrank_span_singleton e0_ne_zero,
    ⟨![1, 0, 0], Submodule.mem_span_singleton_self _, by simp [Fin.sum_univ_three]⟩⟩
  have h96 := card_centralizer_tauLine (h := hU) (hF := hF) (L₀ := L₀) rfl
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_of_orderOf_eq_two hF ht (tauLine hU hF L₀).2)
  rw [← hc, CFSG.natCard_centralizer_conj] at h96
  exact h96

end CFSG.Quasithin.H13.NQBlock
