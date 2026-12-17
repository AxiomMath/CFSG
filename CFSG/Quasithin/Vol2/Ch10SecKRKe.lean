module

public import CFSG.Quasithin.Vol2.Ch10SecKRKb
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecC.KRK

open CFSG.Open CFSG.Quasithin.H13 CFSG.QuasithinUnique

variable {Γ : Type} [Group Γ] [Finite Γ]

namespace K1Hyp

variable {H R J L V₁ : Subgroup Γ} (h : K1Hyp H R J L V₁)
include h

theorem lift_hyp :
    ∃ (I : Type) (_ : Group I) (_ : Finite I) (π : I →* QJ J), Function.Surjective π ∧
      π.ker ≤ Subgroup.center I ∧ IsPGroup 2 π.ker ∧
      ⁅(⊤ : Subgroup I), (⊤ : Subgroup I)⁆ = ⊤ ∧
      ∃ W : Subgroup I, W.map π = imJ J V₁ ∧
        Subgroup.normalizer (W : Set I) ≤
          Subgroup.normalizer (((imJ J L).comap π : Subgroup I) : Set I) := by
  refine ⟨↥J, inferInstance, inferInstance, piJ J, QuotientGroup.mk'_surjective _, ?_,
    isPGroup_ker_piJ, ?_, V₁.subgroupOf J, rfl, ?_⟩
  · rw [QuotientGroup.ker_mk']
    exact h.pCore_le_center
  · have hp := h.quasi.1
    rw [Group.isPerfect_def, commutator_def] at hp
    exact hp
  · intro g hg
    have hgV := (kg7One_mem_normalizer_iff (h.vle.trans h.le) g).mp hg
    have hgL : g ∈ Subgroup.normalizer ((L.subgroupOf J : Subgroup ↥J) : Set ↥J) :=
      (kg7One_mem_normalizer_iff h.le g).mpr (h.vJ ⟨g.2, hgV⟩)
    exact Subgroup.le_normalizer_comap _ (Subgroup.le_normalizer_map _ ⟨g, hgL, rfl⟩)

end K1Hyp

end CFSG.Quasithin.Vol2.Ch10.SecC.KRK
