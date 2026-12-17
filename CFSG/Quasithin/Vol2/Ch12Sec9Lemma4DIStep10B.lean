module

public import CFSG.Quasithin.Vol2.Ch12Sec9Lemma4DIGrp
public import CFSG.Quasithin.Vol2.Ch12Sec9Lemma4DIEnv
public import CFSG.Quasithin.Vol2.Ch12Sec9Lemma4DIStep7
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.Quasithin.H13.C1294

open CFSG.Open CFSG.Quasithin CFSG.Blueprint CFSG.Quasithin.H13

variable {G : Type} [Group G] [Finite G]

open scoped IsMulCommutative

section Env

variable {T L V V₁ V₂ K₁ : Subgroup G} {g : G} {D : HatModelU (u128 V V₁)}

theorem DIEnv.DI_inf_V1 (E : DIEnv T L V V₁ V₂ K₁ g D) :
    E.I ⊓ wcSub T L V V₁ ⊓ V₁ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hvI : v ∈ E.I := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hv).1).1
  have hvV : v ∈ V₁ := (Subgroup.mem_inf.1 hv).2
  set w : Additive ↥E.I := Additive.ofMul ⟨v, hvI⟩ with hw
  have hfix : ∀ γ : (Additive ↥E.I) ≃ₗ[ZMod 2] (Additive ↥E.I), γ w = w := by
    intro γ
    obtain ⟨x, hx⟩ := E.kap.surjective γ
    obtain ⟨k, hkK, hkN, hk⟩ := (L128A.HatU.mem_img D).1 x.2
    have hxe : x = ⟨D.ρ ⟨k, hkN⟩, L128A.HatU.rho_mem_img D hkK hkN⟩ := Subtype.ext hk.symm
    rw [← hx, hxe]
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [E.action hkN (E.hKI hkK) (E.hK₁H hkK) (L128A.HatU.rho_mem_img D hkK hkN) w]
    exact conj_eq_of_card_two (card_V₁ E.hs) (E.hK₁H hkK) hvV
  have hw0 : w = 0 := by
    by_contra hne
    obtain ⟨γ, hγ⟩ := fixed_vector_GL (by rw [E.hM]; norm_num) hne
    exact hγ (hfix γ)
  have h1 : (Additive.toMul w : ↥E.I) = 1 := by
    rw [hw0]
    rfl
  have hv1 : v = 1 := congrArg Subtype.val h1
  rw [hv1]
  exact Subgroup.one_mem _

end Env

end CFSG.Quasithin.H13.C1294
