module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.CtxData

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A

open Subgroup

variable {G : Type} [Group G] [Finite G] {t : G} {L S : Subgroup G} {x₁ x₂ lam rho : G}

omit [Finite G] in
private lemma four_mul {t z : G} (ht2 : t * t = 1) (hz2 : z * z = 1)
    (htz : t * z = z * t) :
    ∀ a ∈ ({g : G | g = 1 ∨ g = t ∨ g = z ∨ g = t * z} : Set G),
      ∀ b ∈ ({g : G | g = 1 ∨ g = t ∨ g = z ∨ g = t * z} : Set G),
      a * b ∈ ({g : G | g = 1 ∨ g = t ∨ g = z ∨ g = t * z} : Set G) := by
  have hzt : z * t = t * z := htz.symm
  have h1 : t * (t * z) = z := by rw [← mul_assoc, ht2, one_mul]
  have h2 : (t * z) * t = z := by rw [mul_assoc, ← htz, h1]
  have h3 : (t * z) * z = t := by rw [mul_assoc, hz2, mul_one]
  have h4 : z * (t * z) = t := by rw [← mul_assoc, hzt, h3]
  have h5 : (t * z) * (t * z) = 1 := by rw [← mul_assoc, h2, hz2]
  intro a ha b hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_ofPred_eq, one_mul, mul_one, ht2, hz2, h1, h2, h3, h4, h5, hzt,
      or_true, true_or]

omit [Finite G] in
private lemma four_inv {t z : G} (ht2 : t * t = 1) (hz2 : z * z = 1)
    (htz : t * z = z * t) :
    ∀ a ∈ ({g : G | g = 1 ∨ g = t ∨ g = z ∨ g = t * z} : Set G),
      a⁻¹ ∈ ({g : G | g = 1 ∨ g = t ∨ g = z ∨ g = t * z} : Set G) := by
  have h1 : t * (t * z) = z := by rw [← mul_assoc, ht2, one_mul]
  have h2 : (t * z) * t = z := by rw [mul_assoc, ← htz, h1]
  have h5 : (t * z) * (t * z) = 1 := by rw [← mul_assoc, h2, hz2]
  intro a ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_ofPred_eq, inv_one, inv_eq_of_mul_eq_one_right ht2,
      inv_eq_of_mul_eq_one_right hz2, inv_eq_of_mul_eq_one_right h5,
      or_true, true_or]

omit [Finite G] in
private lemma mul_self_mem_of_relIndex_two {M K : Subgroup G} (hidx : K.relIndex M = 2)
    (a : M) : (a : G) * (a : G) ∈ K := by
  have h2 : (K.subgroupOf M).index = 2 := hidx
  have h := Subgroup.mul_self_mem_of_index_two h2 a
  rwa [Subgroup.mem_subgroupOf] at h

omit [Finite G] in
theorem mem_invCent_iff {g : G} : g ∈ invCent t ↔ g * t = t * g := by
  rw [invCent]
  exact Subgroup.mem_centralizer_singleton_iff

omit [Finite G] in
theorem twoCore_isPGroup (t : G) : IsPGroup 2 (twoCore t) := by
  rw [twoCore, CFSG.Open.pCoreOf]
  exact CFSG.pCore_isPGroup.map _

omit [Finite G] in
theorem twoCore_le_invCent (t : G) : twoCore t ≤ invCent t := by
  rw [twoCore, CFSG.Open.pCoreOf]
  exact Subgroup.map_subtype_le _

omit [Finite G] in
theorem twoCore_conj_mem (t : G) {g : G} (hg : g ∈ invCent t) {r : G} (hr : r ∈ twoCore t) :
    g * r * g⁻¹ ∈ twoCore t := by
  rw [twoCore, CFSG.Open.pCoreOf] at hr ⊢
  obtain ⟨o', ho', rfl⟩ := hr
  exact ⟨⟨g, hg⟩ * o' * ⟨g, hg⟩⁻¹, CFSG.pCore_normal.conj_mem o' ho' _, rfl⟩

theorem t_ne_one (h : Hyp G t L) : t ≠ 1 := by
  intro ht
  have h2 : orderOf t = 1 := by rw [ht, orderOf_one]
  rw [h.ord_t] at h2
  omega

theorem L_le_invCent (h : Hyp G t L) : L ≤ invCent t := by
  intro l hl
  rw [mem_invCent_iff]
  exact Subgroup.mem_centralizer_iff.mp h.mem_centralizer l hl

theorem generators_mem_L (h : Ctx0 t L S x₁ x₂ lam rho) : x₁ ∈ L ∧ x₂ ∈ L ∧ lam ∈ L := by
  have hmem : ∀ g ∈ ({x₁, x₂, lam} : Set G), g ∈ L := by
    intro g hg
    have hg' : g ∈ S ⊓ L := by
      rw [h.inf_eq]
      exact Subgroup.subset_closure hg
    exact hg'.2
  exact ⟨hmem x₁ (by simp), hmem x₂ (by simp), hmem lam (by simp)⟩

theorem y_z_mem_L (h : Ctx0 t L S x₁ x₂ lam rho) : x₁ ^ 2 ∈ L ∧ (x₁ * x₂) ^ 2 ∈ L := by
  obtain ⟨hx₁, hx₂, -⟩ := generators_mem_L h
  exact ⟨Subgroup.pow_mem L hx₁ 2, Subgroup.pow_mem L (Subgroup.mul_mem L hx₁ hx₂) 2⟩

theorem z_mul_self_ne_one (h : Ctx0 t L S x₁ x₂ lam rho) :
    (x₁ * x₂) ^ 2 * (x₁ * x₂) ^ 2 = 1 ∧ (x₁ * x₂) ^ 2 ≠ 1 :=
  ⟨h.wreath.sq_x₁x₂_mul_self, h.wreath.sq_x₁x₂_ne_one⟩

theorem t_commute_z (h : Ctx0 t L S x₁ x₂ lam rho) : t * (x₁ * x₂) ^ 2 = (x₁ * x₂) ^ 2 * t := by
  have hzH : (x₁ * x₂) ^ 2 ∈ invCent t := L_le_invCent h.hyp (y_z_mem_L h).2
  rw [mem_invCent_iff] at hzH
  exact hzH.symm

theorem mem_closure_t_z (h : Ctx0 t L S x₁ x₂ lam rho) {g : G}
    (hg : g ∈ closure {t, (x₁ * x₂) ^ 2}) :
    g = 1 ∨ g = t ∨ g = (x₁ * x₂) ^ 2 ∨ g = t * (x₁ * x₂) ^ 2 := by
  have ht2 : t * t = 1 := S4B.p12a_hyp_t_sq h.hyp
  have hz2 : (x₁ * x₂) ^ 2 * (x₁ * x₂) ^ 2 = 1 := (z_mul_self_ne_one h).1
  have htz : t * (x₁ * x₂) ^ 2 = (x₁ * x₂) ^ 2 * t := t_commute_z h
  let E : Subgroup G :=
    { carrier := {g : G | g = 1 ∨ g = t ∨ g = (x₁ * x₂) ^ 2 ∨ g = t * (x₁ * x₂) ^ 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        exact four_mul ht2 hz2 htz a ha b hb
      inv_mem' := by
        intro a ha
        exact four_inv ht2 hz2 htz a ha }
  have hEsub : ({t, (x₁ * x₂) ^ 2} : Set G) ⊆ E := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  exact (Subgroup.closure_le (K := E)).mpr hEsub hg

theorem eq_one_or_z_of_mem_closure_t_z_of_mem_L (h : Ctx0 t L S x₁ x₂ lam rho) {g : G}
    (hg : g ∈ closure {t, (x₁ * x₂) ^ 2}) (hgL : g ∈ L) : g = 1 ∨ g = (x₁ * x₂) ^ 2 := by
  rcases mem_closure_t_z h hg with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd (h1 ▸ hgL) (S4B.p12a_hyp_t_not_mem_L h.hyp)
  · exact Or.inr h1
  · exfalso
    have hzL : (x₁ * x₂) ^ 2 ∈ L := (y_z_mem_L h).2
    have hz2 : (x₁ * x₂) ^ 2 * (x₁ * x₂) ^ 2 = 1 := (z_mul_self_ne_one h).1
    have hmem : (t * (x₁ * x₂) ^ 2) * (x₁ * x₂) ^ 2 ∈ L :=
      Subgroup.mul_mem L (h1 ▸ hgL) hzL
    rw [mul_assoc, hz2, mul_one] at hmem
    exact S4B.p12a_hyp_t_not_mem_L h.hyp hmem

theorem odd_mem_L (h : Ctx0 t L S x₁ x₂ lam rho) {g : G} (hg : g ∈ invCent t)
    (hodd : ¬ 2 ∣ orderOf g) : g ∈ L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hFH : twoCore t ⊔ L ≤ invCent t :=
    sup_le (twoCore_le_invCent t) (L_le_invCent h.hyp)
  have hrel : (twoCore t ⊔ L).relIndex (invCent t) ≤ 2 := h.hyp.relIndex_le
  have : (twoCore t ⊔ L).IsFiniteRelIndex (invCent t) :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr Subgroup.finiteIndex_of_finite
  have hrelne : (twoCore t ⊔ L).relIndex (invCent t) ≠ 0 := Subgroup.relIndex_ne_zero
  have hrelcases : (twoCore t ⊔ L).relIndex (invCent t) = 1 ∨
      (twoCore t ⊔ L).relIndex (invCent t) = 2 := by
    have hpos : 0 < (twoCore t ⊔ L).relIndex (invCent t) := Nat.pos_of_ne_zero hrelne
    omega
  have hgF : g ∈ twoCore t ⊔ L := by
    rcases hrelcases with h1 | h2
    · exact (Subgroup.relIndex_eq_one.mp h1) hg
    · have hggF : g * g ∈ twoCore t ⊔ L :=
        mul_self_mem_of_relIndex_two (M := invCent t) (K := twoCore t ⊔ L) h2 ⟨g, hg⟩
      have hodd' : Odd (orderOf g) := by
        rw [← Nat.not_even_iff_odd]
        rwa [even_iff_two_dvd]
      obtain ⟨k, hk⟩ := hodd'
      have hg_eq : g = (g * g) ^ (k + 1) := by
        have h2' : (g * g) ^ (k + 1) = g ^ (2 * (k + 1)) := by
          rw [← pow_two, ← pow_mul g 2]
        rw [h2', show 2 * (k + 1) = orderOf g + 1 by omega, pow_succ,
          pow_orderOf_eq_one, one_mul]
      have hmem := Subgroup.pow_mem (twoCore t ⊔ L) hggF (k + 1)
      rwa [← hg_eq] at hmem
  obtain ⟨p, hp, l, hl, hgl⟩ :=
    (mem_sup_iff_of_commute (twoCore_commute h.hyp)).mp hgF
  have hcomm : Commute p l := twoCore_commute h.hyp p hp l hl
  have hpmlm : p ^ orderOf g * l ^ orderOf g = 1 := by
    rw [← hcomm.mul_pow (orderOf g), ← hgl, pow_orderOf_eq_one]
  have hp_eq : p ^ orderOf g = (l ^ orderOf g)⁻¹ := eq_inv_of_mul_eq_one_left hpmlm
  have hpm_mem_P : p ^ orderOf g ∈ twoCore t := Subgroup.pow_mem (twoCore t) hp (orderOf g)
  have hpm_mem_L : p ^ orderOf g ∈ L := by
    rw [hp_eq]
    exact Subgroup.inv_mem L (Subgroup.pow_mem L hl (orderOf g))
  have hpm1 : p ^ orderOf g = 1 := by
    have hmem : p ^ orderOf g ∈ twoCore t ⊓ L := ⟨hpm_mem_P, hpm_mem_L⟩
    rw [h.hyp.twoCore_inf, Subgroup.mem_bot] at hmem
    exact hmem
  have hdvd : orderOf p ∣ orderOf g := orderOf_dvd_iff_pow_eq_one.mpr hpm1
  obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp (twoCore_isPGroup t)) ⟨p, hp⟩
  have hj' : orderOf p = 2 ^ j := (Subgroup.orderOf_coe ⟨p, hp⟩).trans hj
  have hp1 : p = 1 := by
    have hdvd2 : 2 ^ j ∣ orderOf g := hj' ▸ hdvd
    have hj0 : j = 0 := by
      by_contra hjne
      have h2dvd : 2 ∣ 2 ^ j := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
        simp [pow_succ]
      exact hodd (h2dvd.trans hdvd2)
    rw [hj0, pow_zero] at hj'
    exact orderOf_eq_one_iff.mp hj'
  rw [hgl, hp1, one_mul]
  exact hl

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

end

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public theorem zpowers_t_eq_one_or_t (h : Ctx t L S x₁ x₂ lam rho tau) {p : G}
    (hp : p ∈ zpowers t) : p = 1 ∨ p = t := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hp
  have ht : t * t = 1 := S4B.p12a_hyp_t_sq h.hyp
  have ht2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two, ht]
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · left
    rw [← hk, hm, zpow_mul, ht2, one_zpow]
  · right
    rw [← hk, hm, zpow_add, zpow_mul, ht2, one_zpow, one_mul, zpow_one]

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G}

public lemma mul_self_eq_one_of_mem_closure (h : Ctx0 t L S x₁ x₂ lam rho) {g : G}
    (hg : g ∈ closure {t, (x₁ * x₂) ^ 2}) : g * g = 1 := by
  rcases mem_closure_t_z h hg with rfl | rfl | rfl | rfl
  · exact one_mul 1
  · exact S4B.p12a_hyp_t_sq h.hyp
  · exact (z_mul_self_ne_one h).1
  · have hcomm : Commute t ((x₁ * x₂) ^ 2) := t_commute_z h
    have ht2 : t ^ 2 = 1 := by rw [pow_two, S4B.p12a_hyp_t_sq h.hyp]
    have hz2 : ((x₁ * x₂) ^ 2) ^ 2 = 1 := by rw [pow_two, (z_mul_self_ne_one h).1]
    calc t * (x₁ * x₂) ^ 2 * (t * (x₁ * x₂) ^ 2) = (t * (x₁ * x₂) ^ 2) ^ 2 :=
          (pow_two _).symm
      _ = t ^ 2 * ((x₁ * x₂) ^ 2) ^ 2 := hcomm.mul_pow 2
      _ = 1 := by rw [ht2, hz2, mul_one]

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G}

public theorem _root_.CFSG.OddStandard.SmallF3.HarrisU33.S4A.hyp_conj_mem_L (h : Hyp G t L) {g : G} (hg : g ∈ invCent t) {x : G}
    (hx : x ∈ L) : g * x * g⁻¹ ∈ L := by
  have hxH : x ∈ invCent t := L_le_invCent h hx
  have hmem : (⟨g, hg⟩ : ↥(invCent t)) * (⟨x, hxH⟩ : ↥(invCent t)) *
      (⟨g, hg⟩ : ↥(invCent t))⁻¹ ∈ L.subgroupOf (invCent t) :=
    h.normal.conj_mem ⟨x, hxH⟩ (Subgroup.mem_subgroupOf.mpr hx) ⟨g, hg⟩
  simpa using (Subgroup.mem_subgroupOf.mp hmem)

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G}

public theorem zpowers_t_eq_one_or (h : Hyp G t L) {p : G} (hp : p ∈ zpowers t) :
    p = 1 ∨ p = t := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hp
  have ht : t * t = 1 := S4B.p12a_hyp_t_sq h
  have ht2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two, ht]
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · left
    rw [← hk, hm, zpow_mul, ht2, one_zpow]
  · right
    rw [← hk, hm, zpow_add, zpow_mul, ht2, one_zpow, one_mul, zpow_one]

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G}

public theorem zpowers_t_sq (h : Hyp G t L) {p : G} (hp : p ∈ zpowers t) : p * p = 1 := by
  rcases zpowers_t_eq_one_or h hp with rfl | rfl
  · rw [one_mul]
  · exact S4B.p12a_hyp_t_sq h

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public theorem card_sup_zpowers_of_t_not_mem_of_le_invCent {E : Subgroup G}
    (h : Ctx t L S x₁ x₂ lam rho tau) (hEH : E ≤ invCent t) (htE : t ∉ E) :
    Nat.card (E ⊔ zpowers t : Subgroup G) = 2 * Nat.card E := by
  have hcomm : ∀ a ∈ E, ∀ b ∈ zpowers t, a * b = b * a := by
    intro a ha b hb
    have hat : Commute a t := mem_invCent_iff.mp (hEH ha)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb
    rw [← hk]
    exact (hat.zpow_right k).eq
  have hinf : E ⊓ zpowers t = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    rcases zpowers_t_eq_one_or h.hyp hx.2 with hx1 | hxt
    · rw [hx1]
    · exact absurd (hxt ▸ hx.1) htE
  have hcard := card_sup_of_commute (A := E) (B := zpowers t) hcomm hinf
  rw [hcard, Nat.card_zpowers, h.hyp.ord_t, Nat.mul_comm]

end CFSG.OddStandard.SmallF3.HarrisU33.S4A
