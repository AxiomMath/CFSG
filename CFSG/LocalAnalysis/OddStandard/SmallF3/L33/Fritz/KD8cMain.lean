module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.L33.Fritz.KD8cExcl60
public import CFSG.LocalAnalysis.ComponentClassification.HSFLitKD8cHS
import CFSG.Init.Data.Fin.Basic

public section

namespace CFSG.OddStandard.SmallF3.L33.KD
open CFSG.ComponentClassification.HSFLit

open CFSG Subgroup

namespace KD8c
open CFSG.ComponentClassification.HSFLit.KD8c

open KD7 KD8ab Sec8

variable {X : Type} [Group X] [Finite X] {t : X} {L : Subgroup X} {A : SDData t L}
  {C : A.CaseKD} {S : KDBase A C} {T₁ : Subgroup X}

namespace Conf

namespace T2

namespace Lift

variable {K : Conf S T₁} {T : K.T2}

theorem exists_ghRel (W : T.Lift) (hj : W.j = 0) :
    ∃ z l α₁ α₂ α₃ α₄ x y a : X, GHRel z l α₁ α₂ α₃ α₄ x y a ∧
      closure ({z, l, α₁, α₂, α₃, α₄, x, y, a} : Set X) = T.P := by
  obtain ⟨j, i, hj3, hj4, Q, hQ, hs, hQm, hQn, hcs⟩ := W
  simp only at hj
  subst hj
  let W : T.Lift := ⟨0, i, hj3, hj4, Q, hQ, hs, hQm, hQn, hcs⟩
  let ψ : T22h i →* X := W.ψ
  have hψ : ψ.range = T.P := W.range_ψ
  refine ⟨ψ (gh i 0), ψ (gh i 1), ψ (gh i 2), ψ (gh i 3), ψ (gh i 4), ψ (gh i 5), ψ (gh i 6),
    ψ (gh i 7), ψ (gh i 8), KD8c.ghRel_map ψ (ghRel_hat i), ?_⟩
  rw [← hψ, MonoidHom.range_eq_map, ← closure_gh i, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton]

end Lift

end T2

end Conf


theorem fritzKDSection8c : FritzKDSection8c := by
  intro _ X _ _ _ hnonab _ t L A C S T₁ h4 D₁ D₂ hq₁ hq₂
  let K : Conf S T₁ := ⟨h4, D₁, D₂, hq₁, hq₂⟩
  obtain ⟨T⟩ := K.nonempty_T2
  obtain ⟨W⟩ := T.nonempty_lift
  have hj : W.j = 0 := by
    by_contra h0
    rcases cases_j W.j W.i W.hj3 W.hj4 h0 with h | h
    · exact W.false_of_cert60 hnonab h.1 h.2
    · exact W.false_of_cert hnonab h
  obtain ⟨z, l, α₁, α₂, α₃, α₄, x, y, a, hrel, hcl⟩ := W.exists_ghRel hj
  exact ⟨W.sylow, z, l, α₁, α₂, α₃, α₄, x, y, a, hrel, hcl, W.card_P⟩

end KD8c

end CFSG.OddStandard.SmallF3.L33.KD
