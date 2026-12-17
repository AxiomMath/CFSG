module

public import Mathlib.GroupTheory.Sylow
import CFSG.ClassicalInvolution.Q3.TL4OddMu9F
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
variable {G : Type} [Group G]

public theorem exists_swap_of_sylow [Finite G] (P : Sylow 2 G) {t u g : G}
    (hP : ∀ x ∈ (P : Subgroup G),
      (x * t * x⁻¹ = t ∧ x * u * x⁻¹ = u) ∨ (x * t * x⁻¹ = u ∧ x * u * x⁻¹ = t))
    (hgt : g * t * g⁻¹ = u) (hgu : g * u * g⁻¹ = t) :
    ∃ b ∈ (P : Subgroup G), b * t * b⁻¹ = u := by
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, ∀ x, x ∈ H ↔
      ((x * t * x⁻¹ = t ∧ x * u * x⁻¹ = u) ∨ (x * t * x⁻¹ = u ∧ x * u * x⁻¹ = t)) := by
    refine ⟨{ carrier := {x | (x * t * x⁻¹ = t ∧ x * u * x⁻¹ = u) ∨
                (x * t * x⁻¹ = u ∧ x * u * x⁻¹ = t)}
              mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun x => Iff.rfl⟩
    · intro a b ha hb
      have ea : ∀ w : G, a * b * w * (a * b)⁻¹ = a * (b * w * b⁻¹) * a⁻¹ := fun w => by group
      rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact Or.inl ⟨by rw [ea, hb1, ha1], by rw [ea, hb2, ha2]⟩
      · exact Or.inr ⟨by rw [ea, hb1, ha2], by rw [ea, hb2, ha1]⟩
      · exact Or.inr ⟨by rw [ea, hb1, ha1], by rw [ea, hb2, ha2]⟩
      · exact Or.inl ⟨by rw [ea, hb1, ha2], by rw [ea, hb2, ha1]⟩
    · exact Or.inl ⟨by group, by group⟩
    · intro x hx
      have hx' : (x * t * x⁻¹ = t ∧ x * u * x⁻¹ = u) ∨ (x * t * x⁻¹ = u ∧ x * u * x⁻¹ = t) := hx
      show (x⁻¹ * t * x⁻¹⁻¹ = t ∧ x⁻¹ * u * x⁻¹⁻¹ = u) ∨
        (x⁻¹ * t * x⁻¹⁻¹ = u ∧ x⁻¹ * u * x⁻¹⁻¹ = t)
      rw [inv_inv]
      rcases hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨conj_inv_of h1, conj_inv_of h2⟩
      · exact Or.inr ⟨conj_inv_of h2, conj_inv_of h1⟩
  have hg2 : g * g ∈ Subgroup.centralizer ({t} : Set G) ⊓ Subgroup.centralizer ({u} : Set G) := by
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · have e : g * g * t * (g * g)⁻¹ = t := by
        calc g * g * t * (g * g)⁻¹ = g * (g * t * g⁻¹) * g⁻¹ := by group
          _ = t := by rw [hgt, hgu]
      exact mul_inv_eq_iff_eq_mul.mp e
    · have e : g * g * u * (g * g)⁻¹ = u := by
        calc g * g * u * (g * g)⁻¹ = g * (g * u * g⁻¹) * g⁻¹ := by group
          _ = u := by rw [hgu, hgt]
      exact mul_inv_eq_iff_eq_mul.mp e
  obtain ⟨a, m, hm, hord⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
  obtain ⟨k, hk⟩ := hm
  have hgm : g ^ m = (g * g) ^ k * g := by rw [hk, pow_succ, pow_mul, sq]
  have hc := Subgroup.pow_mem _ hg2 k
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff] at hc
  have hsw : g ^ m * t * (g ^ m)⁻¹ = u ∧ g ^ m * u * (g ^ m)⁻¹ = t := by
    rw [hgm]
    constructor
    · calc (g * g) ^ k * g * t * ((g * g) ^ k * g)⁻¹ =
            (g * g) ^ k * (g * t * g⁻¹) * ((g * g) ^ k)⁻¹ := by group
        _ = u := by rw [hgt, hc.2, mul_inv_cancel_right]
    · calc (g * g) ^ k * g * u * ((g * g) ^ k * g)⁻¹ =
            (g * g) ^ k * (g * u * g⁻¹) * ((g * g) ^ k)⁻¹ := by group
        _ = t := by rw [hgu, hc.1, mul_inv_cancel_right]
  have hm0 : m ≠ 0 := by omega
  have h2 : IsPGroup 2 ↥(Subgroup.zpowers (g ^ m)) := by
    apply IsPGroup.of_card (n := a)
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hm0 ⟨2 ^ a, by rw [hord, mul_comm]⟩, hord,
      Nat.mul_div_cancel _ (by omega)]
  have hgH : g ^ m ∈ H := (hH _).mpr (Or.inr hsw)
  have hPH : (P : Subgroup G) ≤ H := fun x hx => (hH x).mpr (hP x hx)
  have hPs : IsSylow2In (P : Subgroup G) H :=
    ⟨hPH, P.isPGroup, fun V _ hV2 hPV => le_antisymm (P.maximal_isPGroup.2 hV2 hPV) hPV⟩
  obtain ⟨V, hV, hgV⟩ := IsSylow2In.exists_ge h2 (Subgroup.zpowers_le.mpr hgH)
  obtain ⟨h, hhH, hhV⟩ := Thompson.exists_conj_of_isSylow2In hV hPs
  have hb : h * g ^ m * h⁻¹ ∈ (P : Subgroup G) := by
    rw [← hhV]
    exact conj_mem_conjSub (hgV (Subgroup.mem_zpowers _)) h
  refine ⟨h * g ^ m * h⁻¹, hb, ?_⟩
  have e : h * g ^ m * h⁻¹ * t * (h * g ^ m * h⁻¹)⁻¹ =
      h * (g ^ m * (h⁻¹ * t * h) * (g ^ m)⁻¹) * h⁻¹ := by group
  rw [e]
  rcases (hH h).mp hhH with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [conj_inv_of h1, hsw.1, h2]
  · rw [conj_inv_of h2, hsw.2, h1]

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
