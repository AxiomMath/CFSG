module

public import CFSG.Quasithin.Vol2.Ch10SecB5EvL2Q
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Defs

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecB

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

section General

end General

variable {G : Type} [Group G] [Finite G] {Kc S X : Subgroup G} {Q₁ Q₂ : Type} [Group Q₁]
  [Group Q₂] [Finite Q₁] [Finite Q₂] {φ : ↥Kc →* Q₁ × Q₂}

omit [Finite G] in
theorem map_sylow_eq_prod (hφ : Function.Surjective φ) (hS : IsSylowTwoOf S Kc) :
    IsSylowTwoOf ((S.subgroupOf Kc).map ((MonoidHom.fst Q₁ Q₂).comp φ)) ⊤ ∧
      IsSylowTwoOf ((S.subgroupOf Kc).map ((MonoidHom.snd Q₁ Q₂).comp φ)) ⊤ ∧
      (S.subgroupOf Kc).map φ =
        ((S.subgroupOf Kc).map ((MonoidHom.fst Q₁ Q₂).comp φ)).prod
          ((S.subgroupOf Kc).map ((MonoidHom.snd Q₁ Q₂).comp φ)) := by
  have h1 := H13.L619.isSylowTwoOf_map_surj hS ((MonoidHom.fst Q₁ Q₂).comp φ)
    (Prod.fst_surjective.comp hφ)
  have h2 := H13.L619.isSylowTwoOf_map_surj hS ((MonoidHom.snd Q₁ Q₂).comp φ)
    (Prod.snd_surjective.comp hφ)
  refine ⟨h1, h2, eq_of_isSylowTwoOf_top_le (H13.L619.isSylowTwoOf_map_surj hS φ hφ)
    (isPGroup_prod h1.2.1 h2.2.1) ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨s, hs, rfl⟩, ⟨s, hs, rfl⟩⟩

theorem mem_of_proj_mem (hφ : Function.Surjective φ)
    (hker : φ.ker = (pCoreOf 2 Kc).subgroupOf Kc) (hS : IsSylowTwoOf S Kc) {k : ↥Kc}
    (h1 : (φ k).1 ∈ (S.subgroupOf Kc).map ((MonoidHom.fst Q₁ Q₂).comp φ))
    (h2 : (φ k).2 ∈ (S.subgroupOf Kc).map ((MonoidHom.snd Q₁ Q₂).comp φ)) : (k : G) ∈ S := by
  have hO : pCoreOf 2 Kc ≤ S := CFSG.Quasithin.pCoreOf_le_of_isSylowTwoOf hS
  have hmem : φ k ∈ (S.subgroupOf Kc).map φ := by
    rw [(map_sylow_eq_prod hφ hS).2.2]
    exact ⟨h1, h2⟩
  obtain ⟨s, hs, hsk⟩ := hmem
  have hk : s⁻¹ * k ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsk, inv_mul_cancel]
  rw [hker, Subgroup.mem_subgroupOf] at hk
  have : (k : G) = (s : G) * ((s⁻¹ * k : ↥Kc) : G) := by simp
  rw [this]
  exact S.mul_mem hs (hO hk)

omit [Finite G] [Finite Q₁] [Finite Q₂] in
theorem proj_conj_mem {Q : Type} [Group Q] (π : ↥Kc →* Q) {U : Subgroup Q} {x y : G}
    (hxK : x ∈ Kc) (hyK : y ∈ Kc) (hN : π ⟨x, hxK⟩ ∈ Subgroup.normalizer (U : Set Q))
    (hy : π ⟨y, hyK⟩ ∈ U) (hk : x * y * x⁻¹ ∈ Kc) : π ⟨x * y * x⁻¹, hk⟩ ∈ U := by
  have e : (⟨x * y * x⁻¹, hk⟩ : ↥Kc) = ⟨x, hxK⟩ * ⟨y, hyK⟩ * (⟨x, hxK⟩ : ↥Kc)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv]
  exact (Subgroup.mem_normalizer_iff.mp hN _).mp hy

omit [Finite G] [Finite Q₁] [Finite Q₂] in
theorem map_le_normalizer_of_proj
    {Q : Type} [Group Q] [Finite Q] {F : Type} [Field F] [Finite F]
    {n : ℕ} (hn : 2 ≤ n) (he : Even n) (hF : Nat.card F = 2 ^ n)
    (e : Q ≃* Matrix.SpecialLinearGroup (Fin 2) F) (π : ↥Kc →* Q)
    (hU : IsSylowTwoOf ((S.subgroupOf Kc).map π) ⊤) (hXSK : X ⊔ S ≤ Kc)
    (h5 : ¬ 5 ∣ Nat.card ↥(X ⊔ S)) :
    ((X ⊔ S).subgroupOf Kc).map π ≤
      Subgroup.normalizer (((S.subgroupOf Kc).map π : Subgroup Q) : Set Q) := by
  refine le_normalizer_of_not_five_dvd hn he hF e hU
    (Subgroup.map_mono fun x hx => Subgroup.mem_sup_right hx) fun h => h5 ?_
  refine h.trans ((Subgroup.card_map_dvd _ π).trans ?_)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXSK).toEquiv]

theorem le_normalizer_of_pair
    {F₁ F₂ : Type} [Field F₁] [Finite F₁] [Field F₂] [Finite F₂]
    {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (he₁ : Even n₁) (he₂ : Even n₂)
    (hF₁ : Nat.card F₁ = 2 ^ n₁) (hF₂ : Nat.card F₂ = 2 ^ n₂)
    (e₁ : Q₁ ≃* Matrix.SpecialLinearGroup (Fin 2) F₁)
    (e₂ : Q₂ ≃* Matrix.SpecialLinearGroup (Fin 2) F₂) (hφ : Function.Surjective φ)
    (hker : φ.ker = (pCoreOf 2 Kc).subgroupOf Kc) (hS : IsSylowTwoOf S Kc) (hXK : X ≤ Kc)
    (h5 : ¬ 5 ∣ Nat.card ↥(X ⊔ S)) : X ≤ Subgroup.normalizer (S : Set G) := by
  obtain ⟨hU₁, hU₂, -⟩ := map_sylow_eq_prod hφ hS
  have hXSK : X ⊔ S ≤ Kc := sup_le hXK hS.1
  have hN₁ := map_le_normalizer_of_proj hn₁ he₁ hF₁ e₁ _ hU₁ hXSK h5
  have hN₂ := map_le_normalizer_of_proj hn₂ he₂ hF₂ e₂ _ hU₂ hXSK h5
  intro x hx
  have hxK := hXK hx
  have hxXS : (⟨x, hxK⟩ : ↥Kc) ∈ (X ⊔ S).subgroupOf Kc := Subgroup.mem_sup_left hx
  refine mem_normalizer_of_forall_conj_mem fun y hy => ?_
  have hyK := hS.1 hy
  have hk : x * y * x⁻¹ ∈ Kc := Kc.mul_mem (Kc.mul_mem hxK hyK) (Kc.inv_mem hxK)
  exact mem_of_proj_mem hφ hker hS (k := ⟨x * y * x⁻¹, hk⟩)
    (proj_conj_mem ((MonoidHom.fst Q₁ Q₂).comp φ) hxK hyK (hN₁ ⟨_, hxXS, rfl⟩)
      ⟨⟨y, hyK⟩, hy, rfl⟩ hk)
    (proj_conj_mem ((MonoidHom.snd Q₁ Q₂).comp φ) hxK hyK (hN₂ ⟨_, hxXS, rfl⟩)
      ⟨⟨y, hyK⟩, hy, rfl⟩ hk)

end CFSG.Quasithin.Vol2.Ch10.SecB
