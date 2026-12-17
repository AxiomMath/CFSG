module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Hyp

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33

open Subgroup

@[expose] def ctxW {G : Type*} [Group G] (t x₁ x₂ : G) : Subgroup G :=
  twoCore t ⊔ baseGrp x₁ x₂

structure Ctx0 {G : Type} [Group G] [Finite G] (t : G) (L S : Subgroup G)
    (x₁ x₂ lam rho : G) : Prop where
  hyp : Hyp G t L
  le_invCent : S ≤ invCent t
  isPGroup : IsPGroup 2 S
  relIndex_odd : ¬ 2 ∣ S.relIndex (invCent t)
  wreath : WreathRel x₁ x₂ lam
  inf_eq : S ⊓ L = wreathGrp x₁ x₂ lam
  inf_PL : S ⊓ (twoCore t ⊔ L) = twoCore t ⊔ wreathGrp x₁ x₂ lam
  abelian_W : IsMulCommutative (ctxW t x₁ x₂)
  J0_eq : CFSG.ambientMaxCardThompson (twoCore t ⊔ wreathGrp x₁ x₂ lam) = ctxW t x₁ x₂
  PT_eq : twoCore t ⊔ wreathGrp x₁ x₂ lam = ctxW t x₁ x₂ ⊔ zpowers lam
  rho_mem : rho ∈ L
  rho_normalizes : rho ∈ normalizer ((ctxW t x₁ x₂ : Subgroup G) : Set G)
  ord_rho : orderOf rho = 3
  lam_rho : lam * rho * lam⁻¹ = rho⁻¹
  cent_rho : ctxW t x₁ x₂ ⊓ centralizer ({rho} : Set G) = twoCore t
  comm_rho : ⁅ctxW t x₁ x₂, zpowers rho⁆ = baseGrp x₁ x₂
  invol_L : ∀ g ∈ L, g * g = 1 → g ≠ 1 → ∃ c ∈ L, c * (x₁ * x₂) ^ 2 * c⁻¹ = g
  invol_PL : ∀ g ∈ twoCore t ⊔ L, g * g = 1 → g ≠ 1 → ∃ h ∈ invCent t,
    h * g * h⁻¹ = t ∨ h * g * h⁻¹ = (x₁ * x₂) ^ 2 ∨ h * g * h⁻¹ = t * (x₁ * x₂) ^ 2
  invol_PL_distinct : (∀ h ∈ invCent t, h * t * h⁻¹ ≠ (x₁ * x₂) ^ 2) ∧
    (∀ h ∈ invCent t, h * t * h⁻¹ ≠ t * (x₁ * x₂) ^ 2) ∧
    (∀ h ∈ invCent t, h * (x₁ * x₂) ^ 2 * h⁻¹ ≠ t * (x₁ * x₂) ^ 2)

structure Ctx {G : Type} [Group G] [Finite G] (t : G) (L S : Subgroup G)
    (x₁ x₂ lam rho tau : G) : Prop extends Ctx0 t L S x₁ x₂ lam rho where
  ne_fstar : invCent t ≠ twoCore t ⊔ L
  relIndex_two : (twoCore t ⊔ L).relIndex (invCent t) = 2
  index_PT : (twoCore t ⊔ wreathGrp x₁ x₂ lam).relIndex S = 2
  card_S : Nat.card S = 2 ^ 6 * Nat.card (twoCore t)
  S_eq : S = twoCore t ⊔ m12Grp x₁ x₂ lam tau
  tau_mem : tau ∈ S
  tau_not_mem : tau ∉ twoCore t ⊔ L
  tau_sq_mem : tau ^ 2 ∈ twoCore t
  tau_x₁ : tau * x₁ * tau⁻¹ = x₁⁻¹
  tau_x₂ : tau * x₂ * tau⁻¹ = x₂⁻¹
  tau_lam : tau * lam = lam * tau
  tau_rho : tau * rho = rho * tau
  cent_L_tau : L ⊓ centralizer ({tau} : Set G) = closure {x₁ ^ 2, (x₁ * x₂) ^ 2, rho, lam}
  perm_four : Nonempty (↥(L ⊓ centralizer ({tau} : Set G)) ≃* Equiv.Perm (Fin 4))
  cent_T_tau : wreathGrp x₁ x₂ lam ⊓ centralizer ({tau} : Set G) =
    closure {x₁ ^ 2, (x₁ * x₂) ^ 2, lam}
  dihedral : Nonempty (↥(closure {x₁ ^ 2, (x₁ * x₂) ^ 2, lam}) ≃* DihedralGroup 4)
  normal_W : NormalIn (ctxW t x₁ x₂) S
  cent_W : centralizer ((ctxW t x₁ x₂ : Subgroup G) : Set G) = ctxW t x₁ x₂
  invol_outer : ∀ γ ∈ invCent t, γ ∉ twoCore t ⊔ L → γ ^ 2 ∈ twoCore t →
    ∃ h ∈ invCent t, ∃ p ∈ twoCore t, h * γ * h⁻¹ = p * tau
  center_ge : closure {t, (x₁ * x₂) ^ 2} ≤ S ⊓ centralizer (S : Set G)
  center_le : S ⊓ centralizer (S : Set G) ≤ twoCore t ⊔ zpowers ((x₁ * x₂) ^ 2)
  center_omega : ∀ g ∈ S ⊓ centralizer (S : Set G), g ^ 2 = 1 → g ∈ closure {t, (x₁ * x₂) ^ 2}
  m2_PT : ∀ E : Subgroup G, E ≤ twoCore t ⊔ wreathGrp x₁ x₂ lam → CFSG.Open.IsElemAbelian 2 E →
    Nat.card E ≤ 8
  m2_PT_attained : CFSG.Open.IsElemAbelian 2 (closure {t, x₁ ^ 2, (x₁ * x₂) ^ 2}) ∧
    Nat.card (closure {t, x₁ ^ 2, (x₁ * x₂) ^ 2}) = 8
  E16_cases : ∀ E : Subgroup G, E ≤ S → CFSG.Open.IsElemAbelian 2 E → Nat.card E = 16 →
    E ⊓ (twoCore t ⊔ wreathGrp x₁ x₂ lam) = closure {t, x₁ ^ 2, (x₁ * x₂) ^ 2} ∨
    E ⊓ (twoCore t ⊔ wreathGrp x₁ x₂ lam) = closure {t, (x₁ * x₂) ^ 2, lam} ∨
    E ⊓ (twoCore t ⊔ wreathGrp x₁ x₂ lam) = closure {t, (x₁ * x₂) ^ 2, x₁⁻¹ * x₂ * lam}
  cent_baseGrp : invCent t ⊓ centralizer ((baseGrp x₁ x₂ : Subgroup G) : Set G) = ctxW t x₁ x₂
  norm_baseGrp : invCent t ⊓ normalizer ((baseGrp x₁ x₂ : Subgroup G) : Set G) =
    ctxW t x₁ x₂ ⊔ closure {rho, lam, tau}
  normal_norm : NormalIn (ctxW t x₁ x₂ ⊔ zpowers tau)
    (invCent t ⊓ normalizer ((baseGrp x₁ x₂ : Subgroup G) : Set G))

end CFSG.OddStandard.SmallF3.HarrisU33

end

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G}

public theorem pt_wreath_le_L (h : Ctx0 t L S x₁ x₂ lam rho) : wreathGrp x₁ x₂ lam ≤ L := by
  rw [← h.inf_eq]
  exact inf_le_right

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public theorem _root_.CFSG.OddStandard.SmallF3.FritzII.fzrAux_wreath_le_L (h : Ctx t L S x₁ x₂ lam rho tau) :
    wreathGrp x₁ x₂ lam ≤ L := by
  rw [← h.toCtx0.inf_eq]
  exact inf_le_right

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G}

public theorem n4_lam_sq (h : Ctx0 t L S x₁ x₂ lam rho) : lam * lam = 1 := by
  have := pow_orderOf_eq_one lam
  rw [h.wreath.ord_lam, pow_two] at this
  exact this

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.FritzII
open Subgroup
open CFSG.OddStandard.SmallF3.HarrisU33
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public lemma fzb_twoCore_le_invCent (h : Ctx t L S x₁ x₂ lam rho tau) :
    twoCore t ≤ invCent t := by
  rw [← h.hyp.centralizer_eq]
  exact inf_le_right

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G}

public theorem p2_commW (h : Ctx0 t L S x₁ x₂ lam rho) :
    ∀ a ∈ ctxW t x₁ x₂, ∀ b ∈ ctxW t x₁ x₂, a * b = b * a := by
  have : IsMulCommutative (ctxW t x₁ x₂) := h.abelian_W
  intro a ha b hb
  simpa using congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : ctxW t x₁ x₂) ⟨b, hb⟩)

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public theorem p0b_tau_inv_mul (h : Ctx t L S x₁ x₂ lam rho tau) :
    tau * (x₁ * x₂) * tau⁻¹ = (x₁ * x₂)⁻¹ := by
  have h12 : x₁⁻¹ * x₂⁻¹ = x₂⁻¹ * x₁⁻¹ := by
    have h := congrArg Inv.inv h.wreath.comm
    simpa only [mul_inv_rev] using h.symm
  calc tau * (x₁ * x₂) * tau⁻¹ = (tau * x₁ * tau⁻¹) * (tau * x₂ * tau⁻¹) := by group
    _ = x₁⁻¹ * x₂⁻¹ := by rw [h.tau_x₁, h.tau_x₂]
    _ = (x₁ * x₂)⁻¹ := by rw [mul_inv_rev, h12]

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G}

public theorem n4_rho_cube (h : Ctx0 t L S x₁ x₂ lam rho) : rho ^ 3 = 1 := by
  have := pow_orderOf_eq_one rho
  rwa [h.ord_rho] at this

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public lemma ctxW_mul_comm (h : Ctx t L S x₁ x₂ lam rho tau) {a b : G}
    (ha : a ∈ ctxW t x₁ x₂) (hb : b ∈ ctxW t x₁ x₂) : a * b = b * a := by
  have : IsMulCommutative (ctxW t x₁ x₂) := h.toCtx0.abelian_W
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : ↥(ctxW t x₁ x₂)) ⟨b, hb⟩)

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public theorem _root_.CFSG.OddStandard.SmallF3.HarrisU33.S4A.tau_ne_one_of (h : Ctx t L S x₁ x₂ lam rho tau) : tau ≠ 1 := by
  intro h1
  apply h.tau_not_mem
  rw [h1]
  exact Subgroup.mem_sup_left (twoCore t).one_mem

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public lemma twoCore_eq_one_or_eq_t (h : Ctx t L S x₁ x₂ lam rho tau)
    (h43 : twoCore t = zpowers t) {a : G} (ha : a ∈ twoCore t) : a = 1 ∨ a = t := by
  have ha' : a ∈ zpowers t := h43 ▸ ha
  have hdvd : orderOf a ∣ orderOf t := orderOf_dvd_of_mem_zpowers ha'
  have ha2 : a ^ 2 = 1 := by
    have h2 : orderOf a ∣ 2 := by rw [← h.hyp.ord_t]; exact hdvd
    exact orderOf_dvd_iff_pow_eq_one.mp h2
  exact h.hyp.eq_one_or_eq a ha ha2

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public lemma x1x2_tau_sq (h : Ctx t L S x₁ x₂ lam rho tau) (h44 : tau ^ 2 = 1) :
    (tau * (x₁ * x₂)) * (tau * (x₁ * x₂)) = 1 := by
  have hconj := S4B.p0b_tau_inv_mul h
  have hτ2 : tau * tau = 1 := by rw [← pow_two]; exact h44
  calc (tau * (x₁ * x₂)) * (tau * (x₁ * x₂))
      = (tau * (x₁ * x₂) * tau⁻¹) * (tau * tau) * (x₁ * x₂) := by group
    _ = (x₁ * x₂)⁻¹ * 1 * (x₁ * x₂) := by rw [hconj, hτ2]
    _ = 1 := by group

end CFSG.OddStandard.SmallF3.HarrisU33.S4A
