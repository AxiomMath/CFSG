module

public import CFSG.LocalAnalysis.EvenBN.Tits.N.Generic
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.LocalAnalysis.EvenBN.Tits.N

open Subgroup CFSG.Open
open scoped Pointwise

section Conj

variable {Γ : Type*} [Group Γ]

end Conj

section Rank

variable {Γ : Type*} [Group Γ]

theorem map_conj_eq_of_le [Finite Γ] {X : Subgroup Γ} {g : Γ}
    (h : X.map (MulAut.conj g).toMonoidHom ≤ X) : X.map (MulAut.conj g).toMonoidHom = X :=
  Subgroup.eq_of_le_of_card_ge h (by rw [card_map_conj])

theorem mul_conj_mem_centralizer {V : Subgroup Γ} (hcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    {s : Γ} (hs : s ∈ normalizer (V : Set Γ)) (hs2 : s * s = 1) {v : Γ} (hv : v ∈ V) :
    v * (s * v * s⁻¹) ∈ centralizer ({s} : Set Γ) := by
  rw [mem_centralizer_singleton_iff]
  have hsv : s * v * s⁻¹ ∈ V := (mem_normalizer_iff.1 hs v).1 hv
  have hsu : s * (s * v * s⁻¹) * s⁻¹ = v := by
    calc s * (s * v * s⁻¹) * s⁻¹ = (s * s) * v * (s * s)⁻¹ := by group
      _ = v := by rw [hs2]; group
  have key : s * (v * (s * v * s⁻¹)) * s⁻¹ = v * (s * v * s⁻¹) := by
    calc s * (v * (s * v * s⁻¹)) * s⁻¹
        = (s * v * s⁻¹) * (s * (s * v * s⁻¹) * s⁻¹) := by group
      _ = (s * v * s⁻¹) * v := by rw [hsu]
      _ = v * (s * v * s⁻¹) := hcomm _ hsv v hv
  calc v * (s * v * s⁻¹) * s = (s * (v * (s * v * s⁻¹)) * s⁻¹) * s := by rw [key]
    _ = s * (v * (s * v * s⁻¹)) := by group

noncomputable def commMap (V : Subgroup Γ) (s : Γ) (hs : s ∈ normalizer (V : Set Γ))
    (hV : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) : ↥V →* ↥V :=
  MonoidHom.mk' (fun v => ⟨(v : Γ) * (s * v * s⁻¹),
      V.mul_mem v.2 ((mem_normalizer_iff.1 hs v).1 v.2)⟩)
    (fun a b => by
      apply Subtype.ext
      have ha : s * (a : Γ) * s⁻¹ ∈ V := (mem_normalizer_iff.1 hs a).1 a.2
      have hcomm := hV (b : Γ) b.2 (s * a * s⁻¹) ha
      show (a : Γ) * b * (s * (a * b) * s⁻¹) = (a * (s * a * s⁻¹)) * (b * (s * b * s⁻¹))
      calc (a : Γ) * b * (s * (a * b) * s⁻¹) = a * (b * (s * a * s⁻¹)) * (s * b * s⁻¹) := by group
        _ = a * ((s * a * s⁻¹) * b) * (s * b * s⁻¹) := by rw [hcomm]
        _ = _ := by group)

theorem two_pow_five_le_card_inf_centralizer [Finite Γ] {V : Subgroup Γ}
    (hcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) (hsq : ∀ a ∈ V, a * a = 1)
    (hV : Nat.card V = 2 ^ 10) {s : Γ} (hs : s ∈ normalizer (V : Set Γ)) (hs2 : s * s = 1) :
    2 ^ 5 ≤ Nat.card ↥(V ⊓ centralizer ({s} : Set Γ)) := by
  set φ := commMap V s hs hcomm with hφ
  have hφv : ∀ v : ↥V, ((φ v : ↥V) : Γ) = (v : Γ) * (s * v * s⁻¹) := fun v => rfl
  have hker : φ.ker ≤ (centralizer ({s} : Set Γ)).subgroupOf V := by
    intro v hv
    have h1 : (v : Γ) * (s * v * s⁻¹) = 1 := by
      have := congrArg Subtype.val (MonoidHom.mem_ker.1 hv)
      rw [hφv] at this
      simpa using this
    have h2 : s * (v : Γ) * s⁻¹ = (v : Γ) := by
      have h3 : (v : Γ)⁻¹ = v := inv_eq_of_mul_eq_one_right (hsq v v.2)
      calc s * (v : Γ) * s⁻¹ = (v : Γ)⁻¹ := eq_inv_of_mul_eq_one_right h1
        _ = v := h3
    rw [mem_subgroupOf, mem_centralizer_singleton_iff]
    calc (v : Γ) * s = s * v * s⁻¹ * s := by rw [h2]
      _ = s * v := by group
  have hrange : φ.range ≤ (centralizer ({s} : Set Γ)).subgroupOf V := by
    rintro _ ⟨v, rfl⟩
    rw [mem_subgroupOf, hφv]
    exact mul_conj_mem_centralizer hcomm hs hs2 v.2
  have hcard := Subgroup.card_ker_mul_card_range φ
  have h1 := Subgroup.card_le_of_le hker
  have h2 := Subgroup.card_le_of_le hrange
  have hc : Nat.card ((centralizer ({s} : Set Γ)).subgroupOf V) =
      Nat.card ↥(V ⊓ centralizer ({s} : Set Γ)) := by
    have e : Nat.card ((centralizer ({s} : Set Γ)).subgroupOf V) =
        Nat.card ↥(centralizer ({s} : Set Γ) ⊓ V) := by
      rw [← Subgroup.inf_subgroupOf_right]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right :
        centralizer ({s} : Set Γ) ⊓ V ≤ V)).toEquiv
    rw [e, inf_comm]
  rw [hc] at h1 h2
  rw [hV] at hcard
  by_contra hlt
  push Not at hlt
  have : Nat.card ↥(V ⊓ centralizer ({s} : Set Γ)) ≤ 31 := by omega
  have := Nat.mul_le_mul (h1.trans this) (h2.trans this)
  omega

theorem le_normalizer_sup_inf_centralizer [Finite Γ] {V : Subgroup Γ}
    (hcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) (hsq : ∀ a ∈ V, a * a = 1)
    {s : Γ} (hs : s ∈ normalizer (V : Set Γ)) (hs2 : s * s = 1) :
    V ≤ normalizer ((zpowers s ⊔ (V ⊓ centralizer ({s} : Set Γ)) : Subgroup Γ) : Set Γ) := by
  intro v hv
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply map_conj_eq_of_le
  rw [Subgroup.map_sup]
  refine sup_le ?_ ?_
  · rw [MonoidHom.map_zpowers, zpowers_le]
    have hvv : (v : Γ)⁻¹ = v := inv_eq_of_mul_eq_one_right (hsq v hv)
    have hw : v * (s * v * s⁻¹) ∈ V ⊓ centralizer ({s} : Set Γ) :=
      ⟨V.mul_mem hv ((mem_normalizer_iff.1 hs v).1 hv), mul_conj_mem_centralizer hcomm hs hs2 hv⟩
    have e : (MulAut.conj v).toMonoidHom s = v * (s * v * s⁻¹) * s := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hvv]
      group
    rw [e]
    exact mul_mem (Subgroup.mem_sup_right hw) (Subgroup.mem_sup_left (mem_zpowers s))
  · rintro _ ⟨c, hc, rfl⟩
    have hcv : v * c = c * v := hcomm v hv c hc.1
    have e : (MulAut.conj v).toMonoidHom c = c := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hcv]
      group
    rw [e]
    exact Subgroup.mem_sup_right hc

theorem le_pRank_of_isElemAbelian [Finite Γ] {H E : Subgroup Γ} (hE : E ≤ H)
    (hEa : IsElemAbelian 2 E) {k : ℕ} (hk : Nat.card E = 2 ^ k) : k ≤ pRank 2 H := by
  unfold pRank
  apply le_csSup
  · refine ⟨Nat.card Γ, ?_⟩
    rintro j ⟨E', -, -, hj⟩
    have h1 : 2 ^ j ≤ Nat.card Γ := hj ▸ Subgroup.card_le_card_group E'
    exact (Nat.lt_two_pow_self (n := j)).le.trans h1
  · exact ⟨E, hE, hEa, hk⟩

theorem mem_maxElemAbelian2_of_card_eq {R V E : Subgroup Γ} (hV : V ∈ maxElemAbelian2 R)
    (hE : E ≤ R) (hEa : IsElemAbelian 2 E) (hcard : Nat.card E = Nat.card V) :
    E ∈ maxElemAbelian2 R :=
  ⟨hE, hEa, fun D hD hDa => by rw [hcard]; exact hV.2.2 D hD hDa⟩

end Rank


end CFSG.LocalAnalysis.EvenBN.Tits.N
