module

public import TauCeti.Algebra.Group.Subgroup.Map

public section

namespace Subgroup

theorem closure_subgroupOf {G : Type*} [Group G] {H : Subgroup G} {S : Set G} (hSH : S ⊆ H) :
    (Subgroup.closure S).subgroupOf H = Subgroup.closure (H.subtype ⁻¹' S) :=
  ((MonoidHom.closure_preimage_eq_of_injective H.subtype H.subtype_injective
      (by simpa using hSH)).trans
    (Subgroup.comap_subtype _ _)).symm

end Subgroup

end
