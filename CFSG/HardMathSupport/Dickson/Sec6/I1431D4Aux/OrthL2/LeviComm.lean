module

public import CFSG.HardMathSupport.Dickson.Sec6.I1431D4Aux.OrthL2.Levi
public import CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.Block
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431.OrthL2

open CFSG.ClassicalGroups.Orthogonal QuadraticMap

section Closure

end Closure

section Eichler

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

end Eichler

section Levi

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

@[expose] def swapPair (P : HypPair Q) : HypPair Q := ⟨P.f, P.e, P.Q_f, P.Q_e, P.polar_fe⟩

theorem orth_swapPair_right {A B : HypPair Q} (h : A.Orth B) : A.Orth (swapPair B) where
  ee := h.ef
  ef := h.ee
  fe := h.ff
  ff := h.fe

theorem leviV_comm_swap {A B : HypPair Q} (h : A.Orth B) :
    ∀ u ∈ leviV Q A.e B.e A.f B.f, ∀ v ∈ leviV Q A.e B.f A.f B.e, u * v = v * u := by
  refine LieType.Chevalley.closure_commute ?_
  have hAe := A.Q_e
  have hAf := A.Q_f
  have hBe := B.Q_e
  have hBf := B.Q_f
  have hff : polar Q B.f A.f = 0 := by rw [polar_comm, h.ff]
  have hfe : polar Q B.e A.f = 0 := by rw [polar_comm, h.fe]
  rintro s (⟨c, rfl⟩ | ⟨c, rfl⟩) t (⟨c', rfl⟩ | ⟨c', rfl⟩)
  ·
    exact rootGroup_commute (eichler_smul_mem_rootGroup_left h.ef c)
      (eichler_smul_mem_rootGroup_left h.ee c')
  ·
    exact rootGroup_commute (SeitzReduction.OmegaPilot.eichler_smul_mem_rootGroup_right hAe hBf h.ef c)
      (eichler_smul_mem_rootGroup_left hff c')
  ·
    exact rootGroup_commute (eichler_smul_mem_rootGroup_left (polar_comm Q B.e A.f ▸ h.fe) c)
      (SeitzReduction.OmegaPilot.eichler_smul_mem_rootGroup_right hAe hBe h.ee c')
  ·
    exact rootGroup_commute (SeitzReduction.OmegaPilot.eichler_smul_mem_rootGroup_right hBe hAf hfe c)
      (SeitzReduction.OmegaPilot.eichler_smul_mem_rootGroup_right hBf hAf hff c')

end Levi

end CFSG.HardMathSupport.Dickson.Sec6.I1431.OrthL2
