module

public import CFSG.GF2Type.SmithTypeE.DMod.Card
public import CFSG.GF2Type.SmithTypeE.DMod.StabOrbit
public import CFSG.GF2Type.SmithTypeE.E7.Compat
public import CFSG.LargeExtraspecial.S14SMHLevi
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.LargeExtraspecial.S14SMHLevi

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.GF2Type.SmithTypeE.E7

open Subgroup CFSG.Open CFSG.LargeExtraspecial CFSG.LargeExtraspecial.S14
open CFSG.GF2Type.SmithTypeE.DMod

section TD6Card


theorem card_stabilizer_TD6_all (k : Fin 365211) :
    Nat.card ↥(MulAction.stabilizer ↥TD6 k) = Nat.card ↥TD6 / 365211 := by
  have horb : MulAction.orbit ↥TD6 k = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨g, hg, hga⟩ := exists_mem_TD6_apply_zero_eq a
    obtain ⟨g', hg', hg'k⟩ := exists_mem_TD6_apply_zero_eq k
    refine ⟨⟨g * g'⁻¹, TD6.mul_mem hg (TD6.inv_mem hg')⟩, ?_⟩
    show (g * g'⁻¹) k = a
    rw [← hg'k]
    simp [hga]
  have h := (MulAction.stabilizer ↥TD6 k).card_mul_index
  rw [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_eq_fintype_card (α := Fin 365211),
    Fintype.card_fin] at h
  omega

end TD6Card

variable {G : Type} [Group G] [Finite G]

section Ident


theorem nonempty_mulEquiv_omega_of_card_centralizer (hC : SmithE7Compat) [IsSimpleGroup G]
    (S : Setting G) (hw : S.width = 16) (hU : Nonempty (S.Mbar ≃* timmesfeldOmegaPlus 6))
    {K : Subgroup G} (hKM : K ≤ S.M) [IsSimpleGroup K] (h2 : 2 < Nat.card K)
    {x : G} (hxK : x ∈ K) (hx : IsConj S.z x) (hxQ : x ∉ S.QG)
    (hcard : 136982613196800 ≤ Nat.card ↥(K ⊓ centralizer ({x} : Set G))) :
    Nonempty (K ≃* timmesfeldOmegaPlus 6) := by
  classical
  obtain ⟨φ, ψ, -, -, -, h2', -⟩ := hC G S hw hU
  have hinj := toMbar_injective_of_simple S hKM h2
  let e₂ : K →* ↥TD6 := ψ.toMonoidHom.comp (SMH.toMbar S hKM)
  have he₂ : Function.Injective e₂ := ψ.injective.comp hinj
  let e : K →* Equiv.Perm (Fin 365211) := TD6.subtype.comp e₂
  have he : Function.Injective e := Subtype.val_injective.comp he₂
  have heT : ∀ k : K, e k ∈ TD6 := fun k => (e₂ k).2
  have hK''T : e.range ≤ TD6 := by rintro _ ⟨k, rfl⟩; exact heT k
  have : IsSimpleGroup e.range := (MonoidHom.ofInjective he).symm.isSimpleGroup
  obtain ⟨k₀, hk₀⟩ := h2' x (hKM hxK) hx hxQ
  have hex : e ⟨x, hxK⟩ = tvP k₀ := congrArg Subtype.val hk₀
  have hfix : ∀ a : K, (a : G) * x = x * a → e a k₀ = k₀ := fun a ha => by
    have hc : e a * tvP k₀ * (e a)⁻¹ = tvP k₀ := by
      rw [← hex, ← map_mul, ← map_inv, ← map_mul,
        show a * ⟨x, hxK⟩ * a⁻¹ = ⟨x, hxK⟩ from Subtype.ext (by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [ha]; group)]
    rw [mul_tvP_mul_inv (heT a)] at hc
    exact tvP_injective hc
  let f : ↥(K ⊓ centralizer ({x} : Set G)) → ↥(MulAction.stabilizer ↥TD6 k₀) := fun a =>
    ⟨⟨e ⟨a, (mem_inf.mp a.2).1⟩, heT _⟩, by
      rw [MulAction.mem_stabilizer_iff]
      exact hfix _ (mem_centralizer_singleton_iff.mp (mem_inf.mp a.2).2)⟩
  have hf : Function.Injective f := fun a b hab => by
    have := congrArg
      (fun w : ↥(MulAction.stabilizer ↥TD6 k₀) => ((w : ↥TD6) : Equiv.Perm (Fin 365211))) hab
    have h1 := he this
    exact Subtype.ext (congrArg (fun w : K => (w : G)) h1)
  have hfs : Function.Surjective f := by
    refine (Function.Injective.bijective_of_nat_card_le hf ?_).2
    rw [card_stabilizer_TD6_all, card_TD6]
    have hord : CFSG.Open.ordD 6 2 / 365211 = 136982613196800 := by
      norm_num [CFSG.Open.ordD, Finset.prod_Icc_succ_top]
    rw [hord]
    exact hcard
  have hstab : ∀ g ∈ TD6, g k₀ = k₀ → g ∈ e.range := by
    intro g hg hgk
    obtain ⟨a, ha⟩ := hfs ⟨⟨g, hg⟩, by rw [MulAction.mem_stabilizer_iff]; exact hgk⟩
    exact ⟨_, congrArg (fun w : ↥(MulAction.stabilizer ↥TD6 k₀) =>
      ((w : ↥TD6) : Equiv.Perm (Fin 365211))) ha⟩
  have hT := eq_TD6_of_stabilizer_le hK''T k₀ hstab
  exact ⟨(MonoidHom.ofInjective he).trans ((MulEquiv.subgroupCongr hT).trans omegaTD6.symm)⟩

end Ident

end CFSG.GF2Type.SmithTypeE.E7
