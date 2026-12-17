module

public import CFSG.Quasithin.EmptyFaithful.S153QDef

public section

namespace CFSG.Quasithin

namespace S153Q

namespace Q1

theorem hatGrp_map {G K : Type*} [Group G] [Group K] {Γ₀ Ah₀ : Subgroup G} {z₀ : G}
    (h : HatGrp Γ₀ Ah₀ z₀) (f : G →* K) (hf : Function.Injective f) {Γ : Subgroup K}
    (hΓ : Γ = Γ₀.map f) : HatGrp Γ (Ah₀.map f) (f z₀) := by
  subst hΓ
  have hmem : ∀ x : G, f x ∈ Ah₀.map f ↔ x ∈ Ah₀ := fun x => Subgroup.mem_map_iff_mem hf
  refine
    { Ah_le := Subgroup.map_mono h.Ah_le
      Ah_norm := ?_
      index2 := ?_
      z_mem := ⟨z₀, h.z_mem, rfl⟩
      z_ne := fun e => h.z_ne (hf (by rw [e, map_one]))
      z_cube := by rw [← map_pow, h.z_cube, map_one]
      z_central := ?_
      outer := ?_
      perfect := ?_
      card := ?_
      psi := ?_
      gen_odd := ?_ }
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨a, ha, rfl⟩
    exact ⟨g * a * g⁻¹, h.Ah_norm g hg a ha, by simp⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hng hng'
    rw [← map_mul]
    exact ⟨g * g', h.index2 g hg g' hg' (fun hh => hng ((hmem g).2 hh))
      (fun hh => hng' ((hmem g').2 hh)), rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [← map_mul, ← map_mul, h.z_central g hg]
  · rintro _ ⟨t, ht, rfl⟩ hnt
    have e : f t * f z₀ * (f t)⁻¹ = f (t * z₀ * t⁻¹) := by simp
    rw [e, h.outer t ht (fun hh => hnt ((hmem t).2 hh)), map_inv]
  · rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono h.perfect
  · rw [Subgroup.card_map_of_injective hf]
    exact h.card
  · obtain ⟨ψ, hψs, hψk⟩ := h.psi
    let e := Subgroup.equivMapOfInjective Ah₀ f hf
    refine ⟨ψ.comp e.symm.toMonoidHom, hψs.comp e.symm.surjective, fun g => ?_⟩
    obtain ⟨g₀, rfl⟩ := e.surjective g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      Subgroup.coe_equivMapOfInjective_apply, e]
    rw [hψk g₀, ← MonoidHom.map_zpowers]
    exact (Subgroup.mem_map_iff_mem hf).symm
  · intro X hX
    refine Subgroup.map_le_iff_le_comap.2 (h.gen_odd (X.comap f) fun x hx hxo => ?_)
    exact hX (f x) ⟨x, hx, rfl⟩ (by rwa [orderOf_injective f hf])

end Q1

end S153Q

end CFSG.Quasithin
