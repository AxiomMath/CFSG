module

public import CFSG.LieType.SeitzGeneration.RegimesOuterNarrow
public import CFSG.RankThree.PartOne.CTP.SeitzField
public import CFSG.RankThree.PartOne.CTP.StrongPClassification

public section

namespace CFSG.LieType.SeitzGeneration

open CFSG.Open CFSG.RankThree.PartOne.CTP

section Bridge

variable {K : Type*} [Group K]

theorem closure_fixUnion_eq_planeClosure (E : Subgroup (MulAut K)) :
    Subgroup.closure (fixUnion E) = planeClosure E := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro k ⟨F, hFE, hFb, hk⟩
    obtain ⟨⟨φ, hφF⟩, hφ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hFb
    exact mem_planeClosure_of_fixed (hFE hφF) (fun h => hφ1 (Subtype.ext h)) (hk φ hφF)
  · refine (Subgroup.closure_le _).mpr ?_
    rintro k ⟨e, he, he1, hk⟩
    exact Subgroup.subset_closure (fixedSubgroup_subset_fixUnion he he1 hk)

theorem planeGen_iff_closure_fixUnion (E : Subgroup (MulAut K)) :
    PlaneGen E ↔ Subgroup.closure (fixUnion E) = ⊤ := by
  rw [PlaneGen, closure_fixUnion_eq_planeClosure]

end Bridge

section Transport

variable {K P : Type*} [Group K] [Group P]

theorem isElemAbelian_map_congr (e : K ≃* P) {p : ℕ} {E : Subgroup (MulAut K)}
    (hE : IsElemAbelian p E) : IsElemAbelian p (E.map (MulAut.congr e).toMonoidHom) :=
  CFSG.PreuniquenessRankFour.Helpers.elementary_abelian_map p hE _

theorem planeGen_of_outer_model (e : K ≃* P) {E : Subgroup (MulAut K)}
    (h : PlaneGen (E.map (MulAut.congr e).toMonoidHom)) : PlaneGen E :=
  (planeGen_map_congr e E).mp h

end Transport

end CFSG.LieType.SeitzGeneration
