module

public import CFSG.GroupTheory.ABGLocalTools.Basic

public section

namespace CFSG.GroupTheory

theorem map_subgroupOf_equivMapOfInjective {G G' : Type*} [Group G] [Group G'] (e : G →* G')
    (he : Function.Injective e) (A K : Subgroup G) :
    (A.subgroupOf K).map (K.equivMapOfInjective e he).toMonoidHom =
      (A.map e).subgroupOf (K.map e) := by
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
    Subtype.ext_iff, Subgroup.coe_equivMapOfInjective_apply]
  constructor
  · rintro ⟨k, hk, hkx⟩
    exact ⟨k, hk, hkx⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨k, hkK, hk⟩ := hx
    have hhk : h = k := he (by simpa using hk.symm)
    subst hhk
    exact ⟨⟨h, hkK⟩, hh, rfl⟩

theorem isSylowOf_map_mulEquiv {p : ℕ} [Fact p.Prime] {Q Q' : Type*} [Group Q] [Group Q']
    [Finite Q] [Finite Q'] (e : Q ≃* Q') {P K : Subgroup Q} :
    CFSG.ABGLocalTools.IsSylowOf p (P.map e.toMonoidHom) (K.map e.toMonoidHom) ↔
      CFSG.ABGLocalTools.IsSylowOf p P K := by
  rw [CFSG.ABGLocalTools.isSylowOf_iff, CFSG.ABGLocalTools.isSylowOf_iff,
    Subgroup.map_le_map_iff_of_injective e.injective,
    Subgroup.relIndex_map_map_of_injective _ _ e.injective]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h => h.of_equiv (e.subgroupMap P).symm, fun h => h.of_equiv (e.subgroupMap P)⟩
    Iff.rfl)

end CFSG.GroupTheory
