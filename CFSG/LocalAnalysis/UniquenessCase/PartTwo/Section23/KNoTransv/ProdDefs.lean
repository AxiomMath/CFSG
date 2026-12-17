module

public import Mathlib.Algebra.Group.Subgroup.Ker

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

variable {G S₀ : Type*} [Group G] [Group S₀] {H : Subgroup G}

@[expose] def prodFst (g : ↥H →* S₀ × S₀) : Subgroup G :=
  ((MonoidHom.snd S₀ S₀).comp g).ker.map H.subtype

@[expose] def prodSnd (g : ↥H →* S₀ × S₀) : Subgroup G :=
  ((MonoidHom.fst S₀ S₀).comp g).ker.map H.subtype

end CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

end

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv
open Subgroup
variable {G : Type*} {S₀ : Type*} [Group G] [Group S₀] {H : Subgroup G}

public lemma subgroupOf_prodSnd (g : ↥H →* S₀ × S₀) :
    (prodSnd g).subgroupOf H = ((MonoidHom.fst S₀ S₀).comp g).ker := by
  change ((((MonoidHom.fst S₀ S₀).comp g).ker.map H.subtype).subgroupOf H) =
    ((MonoidHom.fst S₀ S₀).comp g).ker
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_subtype_le _)]

end CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv
open Subgroup
variable {G : Type*} {S₀ : Type*} [Group G] [Group S₀] {H : Subgroup G}

public lemma subgroupOf_prodFst (g : ↥H →* S₀ × S₀) :
    (prodFst g).subgroupOf H = ((MonoidHom.snd S₀ S₀).comp g).ker := by
  change ((((MonoidHom.snd S₀ S₀).comp g).ker.map H.subtype).subgroupOf H) =
    ((MonoidHom.snd S₀ S₀).comp g).ker
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_subtype_le _)]

end CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv
open Subgroup
variable {G : Type*} {S₀ : Type*} [Group G] [Group S₀] {H : Subgroup G}

public theorem map_prodFst_subgroupOf_eq (g : ↥H →* S₀ × S₀)
    (hg : Function.Surjective g) :
    ((prodFst g).subgroupOf H).map g = (MonoidHom.snd S₀ S₀).ker := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    rw [subgroupOf_prodFst] at hx
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hg y
    refine ⟨x, ?_, rfl⟩
    rw [subgroupOf_prodFst]
    exact hy

end CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv
open Subgroup
variable {G : Type*} {S₀ : Type*} [Group G] [Group S₀] {H : Subgroup G}

public theorem map_prodSnd_subgroupOf_eq (g : ↥H →* S₀ × S₀)
    (hg : Function.Surjective g) :
    ((prodSnd g).subgroupOf H).map g = (MonoidHom.fst S₀ S₀).ker := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    rw [subgroupOf_prodSnd] at hx
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hg y
    refine ⟨x, ?_, rfl⟩
    rw [subgroupOf_prodSnd]
    exact hy

end CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv
