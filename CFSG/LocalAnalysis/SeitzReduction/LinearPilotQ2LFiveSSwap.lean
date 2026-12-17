module

public import CFSG.LocalAnalysis.SeitzReduction.LinearPilotQ2LFiveSAbs
public import CFSG.LocalAnalysis.ComponentClassification.M12CoverKernelBasic
public import Mathlib.Order.CompletePartialOrder
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Lattice_2
import CFSG.Shared.Mathlib.GroupTheory.Index_3
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.SeitzReduction.LinearPilot

open Subgroup

variable {G : Type*} [Group G]

section Helpers

end Helpers

section Decomp

variable {A : Subgroup G} {t : G}

theorem exists_eq_mul_conj_of_mem_sup (ht : t * t = 1)
    (hinf : A ⊓ A.map (MulAut.conj t).toMonoidHom = ⊥)
    (hc : ∀ a ∈ A, ∀ b ∈ A.map (MulAut.conj t).toMonoidHom, a * b = b * a) {u : G}
    (hu : u ∈ A ⊔ A.map (MulAut.conj t).toMonoidHom) (hut : u * t = t * u) :
    ∃ x ∈ A, u = x * (t * x * t⁻¹) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hc hu
  have hb' : t * b * t⁻¹ ∈ A := (diag_mem_map_conj_iff ht).1 hb
  have ha' : t * a * t⁻¹ ∈ A.map (MulAut.conj t).toMonoidHom :=
    (diag_mem_map_conj_iff ht).2 (by rwa [conj_conj_of_sq ht])
  have h2 : t * (a * b) * t⁻¹ = a * b := by rw [← hut, mul_inv_cancel_right]
  have h1 : a * b = (t * b * t⁻¹) * (t * a * t⁻¹) := by
    calc a * b = t * (a * b) * t⁻¹ := h2.symm
      _ = (t * a * t⁻¹) * (t * b * t⁻¹) := by group
      _ = (t * b * t⁻¹) * (t * a * t⁻¹) := (hc _ hb' _ ha').symm
  obtain ⟨-, h4⟩ := eq_of_mul_eq_mul hinf ha hb' hb ha' h1
  exact ⟨a, ha, by rw [h4]⟩

theorem map_conj_inf_eq (ht : t * t = 1) {W₀ : Subgroup G} (htW₀ : t ∈ normalizer (W₀ : Set G)) :
    (W₀ ⊓ A).map (MulAut.conj t).toMonoidHom = W₀ ⊓ A.map (MulAut.conj t).toMonoidHom := by
  ext z
  constructor
  · rintro ⟨w, ⟨hwW, hwA⟩, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine Subgroup.mem_inf.2 ⟨(mem_normalizer_iff.1 htW₀ w).1 hwW, ?_⟩
    rw [diag_mem_map_conj_iff ht, conj_conj_of_sq ht]
    exact hwA
  · intro hz
    obtain ⟨hzW, hzA⟩ := Subgroup.mem_inf.1 hz
    refine ⟨t * z * t⁻¹, Subgroup.mem_inf.2 ⟨(mem_normalizer_iff.1 htW₀ z).1 hzW,
      (diag_mem_map_conj_iff ht).1 hzA⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact conj_conj_of_sq ht z

end Decomp

section Sixteen

variable [Finite G] {A W₀ : Subgroup G} {t y : G}

theorem sup_inf_eq_of_card_sixteen (ht : t * t = 1)
    (hinf : A ⊓ A.map (MulAut.conj t).toMonoidHom = ⊥)
    (hc : ∀ a ∈ A, ∀ b ∈ A.map (MulAut.conj t).toMonoidHom, a * b = b * a)
    (hW₀ : W₀ ≤ A ⊔ A.map (MulAut.conj t).toMonoidHom) (hW₀2 : ∀ w ∈ W₀, w * w = 1)
    (hW₀c : Nat.card W₀ = 16) (htW₀ : t ∈ normalizer (W₀ : Set G))
    (hV₀ : Nat.card (W₀ ⊓ centralizer ({t} : Set G) : Subgroup G) = 4)
    (hyA : y ∈ A ⊔ A.map (MulAut.conj t).toMonoidHom) (hyW₀ : y ∈ normalizer (W₀ : Set G))
    (hy0 : W₀ ⊓ centralizer ({y} : Set G) = ⊥) (hA16 : ¬ 16 ∣ Nat.card A) :
    Nat.card (W₀ ⊓ A : Subgroup G) = 4 ∧
      (W₀ ⊓ A) ⊔ (W₀ ⊓ A.map (MulAut.conj t).toMonoidHom) = W₀ := by
  set A' : Subgroup G := A.map (MulAut.conj t).toMonoidHom with hA'
  set E : Subgroup G := W₀ ⊓ A with hE
  set E' : Subgroup G := W₀ ⊓ A' with hE'
  have hWc : ∀ v ∈ W₀, ∀ w ∈ W₀, v * w = w * v := fun v hv w hw =>
    comm_of_sq hW₀2 hv hw
  have hEE' : E.map (MulAut.conj t).toMonoidHom = E' := map_conj_inf_eq ht htW₀
  have hE'c : Nat.card E' = Nat.card E := by
    rw [← hEE']
    exact Subgroup.card_map_of_injective (MulAut.conj t).injective
  have hEt : E ⊓ (W₀ ⊓ centralizer ({t} : Set G)) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hzA : z ∈ A := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hz).1).2
    have hzt : z ∈ centralizer ({t} : Set G) := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hz).2).2
    have hzt' : t * z * t⁻¹ = z := by
      rw [mem_centralizer_singleton_iff] at hzt
      rw [← hzt, mul_inv_cancel_right]
    have hzA' : z ∈ A' := (diag_mem_map_conj_iff ht).2 (by rw [hzt']; exact hzA)
    have h1 : z ∈ A ⊓ A' := Subgroup.mem_inf.2 ⟨hzA, hzA'⟩
    rwa [hinf] at h1
  have hEle : Nat.card E ≤ 4 := by
    have hN : W₀ ⊓ centralizer ({t} : Set G) ≤ normalizer (E : Set G) := by
      rw [le_normalizer_iff]
      intro a ha e he
      rw [← hWc e he.1 a ha.1, mul_inv_cancel_right]
      exact he
    have h1 := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf hN
    rw [hEt, Subgroup.card_bot, mul_one, hV₀] at h1
    have h2 : Nat.card (E ⊔ (W₀ ⊓ centralizer ({t} : Set G)) : Subgroup G) ≤ 16 := by
      rw [← hW₀c]
      exact Subgroup.card_le_of_le (sup_le inf_le_left inf_le_left)
    omega
  have hEdvd : Nat.card E ∣ 16 := by
    rw [← hW₀c]
    exact Subgroup.card_dvd_of_le inf_le_left
  have hyE : ∀ e ∈ E, y * e * y⁻¹ ∈ E := by
    intro e he
    exact Subgroup.mem_inf.2 ⟨(mem_normalizer_iff.1 hyW₀ e).1 he.1,
      (mem_normalizer_iff.1 (sup_le_normalizer_of_commute hc hyA) e).1 he.2⟩
  have hE2 : Nat.card E ≠ 2 := by
    intro h2
    have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (by rw [h2]; norm_num)
    obtain ⟨⟨e, heE⟩, he1⟩ := exists_ne (1 : E)
    have he1' : e ≠ 1 := fun h => he1 (Subtype.ext h)
    have hoe : orderOf e = 2 := orderOf_eq_prime (by rw [sq]; exact hW₀2 e heE.1) he1'
    have hzE : zpowers e = E := by
      refine Subgroup.eq_of_le_of_card_ge ((zpowers_le).2 heE) ?_
      rw [Nat.card_zpowers, hoe, h2]
    have hye : y * e * y⁻¹ ∈ zpowers e := hzE ▸ hyE e heE
    rcases ProperTwoGeneratedCore.involution_zpowers_elements hoe hye with h | h
    · apply he1'
      have h3 : e = y⁻¹ * (y * e * y⁻¹) * y := by group
      rw [h3, h]
      group
    · have h3 : e ∈ W₀ ⊓ centralizer ({y} : Set G) := by
        refine Subgroup.mem_inf.2 ⟨heE.1, ?_⟩
        rw [mem_centralizer_singleton_iff]
        calc e * y = (y * e * y⁻¹) * y := by rw [h]
          _ = y * e := by group
      rw [hy0, Subgroup.mem_bot] at h3
      exact he1' h3
  have hE1 : Nat.card E ≠ 1 := by
    intro h1
    have hEb : E = ⊥ := Subgroup.eq_bot_of_card_eq E h1
    have hE'b : W₀ ⊓ A' = ⊥ := by
      apply Subgroup.eq_bot_of_card_eq
      rw [← hE'c] at h1
      exact h1
    have hN : W₀ ≤ normalizer (A' : Set G) := by
      have hc' : ∀ b ∈ A', ∀ a ∈ A, b * a = a * b := fun b hb a ha => (hc a ha b hb).symm
      exact hW₀.trans (by rw [sup_comm]; exact sup_le_normalizer_of_commute hc')
    have h3 := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf hN
    rw [inf_comm, hE'b, Subgroup.card_bot, mul_one, hW₀c] at h3
    have h4 : Nat.card (A' ⊔ W₀ : Subgroup G) ∣ Nat.card (A ⊔ A' : Subgroup G) :=
      Subgroup.card_dvd_of_le (sup_le le_sup_right hW₀)
    rw [h3, card_sup_of_comm hc hinf] at h4
    have hA'c : Nat.card A' = Nat.card A :=
      Subgroup.card_map_of_injective (MulAut.conj t).injective
    have hpos : 0 < Nat.card A' := Nat.card_pos
    rw [mul_comm (Nat.card A) (Nat.card A')] at h4
    exact hA16 (Nat.dvd_of_mul_dvd_mul_left hpos h4)
  have hE4 : Nat.card E = 4 := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16] at hEdvd
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hEdvd
    interval_cases k <;> simp_all
  refine ⟨hE4, ?_⟩
  have hcEE : ∀ a ∈ E, ∀ b ∈ E', a * b = b * a := fun a ha b hb => hc a ha.2 b hb.2
  have hinfEE : E ⊓ E' = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have h1 : z ∈ A ⊓ A' := Subgroup.mem_inf.2 ⟨hz.1.2, hz.2.2⟩
    rwa [hinf] at h1
  refine Subgroup.eq_of_le_of_card_ge (sup_le inf_le_left inf_le_left) ?_
  rw [card_sup_of_comm hcEE hinfEE, hE'c, hE4, hW₀c]

end Sixteen

section Norm

theorem mem_normalizer_inf_of_swap {W₀ E E' : Subgroup G} {g : G}
    (hgW : W₀.map (MulAut.conj g).toMonoidHom = W₀) (hgE : E.map (MulAut.conj g).toMonoidHom = E')
    (hgE' : E'.map (MulAut.conj g).toMonoidHom = E) :
    g ∈ normalizer ((normalizer (W₀ : Set G) ⊓ normalizer (E : Set G) ⊓
      normalizer (E' : Set G) : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq]
  change (normalizer (W₀ : Set G) ⊓ normalizer (E : Set G) ⊓
      normalizer (E' : Set G)).map (MulAut.conj g).toMonoidHom = _
  rw [map_inf _ _ _ (MulAut.conj g).injective, map_inf _ _ _ (MulAut.conj g).injective,
    map_equiv_normalizer_eq, map_equiv_normalizer_eq, map_equiv_normalizer_eq, hgW, hgE, hgE',
    inf_assoc, inf_comm (normalizer (E' : Set G)), ← inf_assoc]

end Norm

end CFSG.SeitzReduction.LinearPilot
