module

public import CFSG.Milestones.ASVolI.A3Aut.Case5b

public section

namespace CFSG.ASVolI

open CFSG.Open

section FamHelpers

theorem burnsideAut_ne_top_of_isSolvable {X : Type*} [Group X] [Nontrivial X] [Group.IsPerfect X]
    {Y : Subgroup X} (hY : Group.IsSolvable ↥Y) : Y ≠ ⊤ := by
  rintro rfl
  have : Group.IsSolvable X :=
    Group.isSolvable_of_surjective (f := (⊤ : Subgroup X).subtype) (fun x => ⟨⟨x, trivial⟩, rfl⟩)
  have hc := Group.IsSolvable.commutator_lt_top_of_nontrivial X
  rw [(inferInstance : Group.IsPerfect X).commutator_eq_top] at hc
  exact lt_irrefl _ hc

theorem burnsideAut_inn_relIndex_self (S : Type*) [Group S] :
    ¬ 2 ∣ (MulAut.conj : S →* MulAut S).range.relIndex (MulAut.conj : S →* MulAut S).range := by
  rw [Subgroup.relIndex_self]
  norm_num

theorem burnsideAut_map_inn_le_innDiag {S M : Type} [Group S] [Group M] (e : S ≃* M) :
    (MulAut.conj : M →* MulAut M).range.map (MulAut.congr e.symm).toMonoidHom ≤
      ChA.innDiagSubgroup S := by
  rw [burnsideAut_map_inn_congr]
  exact burnsideAut_inn_le_innDiag S

end FamHelpers

end CFSG.ASVolI
