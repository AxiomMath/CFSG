module

public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Fintype.CardEmbedding
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Data.ZMod.Basic

public section

namespace CFSG.Quasithin

open Subgroup

private def quatHom {A : Type*} [Group A] [Finite A] (i j : A) (hn : orderOf i = 4)
    (hrel : j * i * j⁻¹ = i⁻¹) (hjj : j * j = i * i) : QuaternionGroup 2 →* A where
  toFun
    | QuaternionGroup.a k => i ^ k.val
    | QuaternionGroup.xa k => j * i ^ k.val
  map_one' := by
    change i ^ 0 = 1
    simp
  map_mul' := by
    rintro (k | k) (l | l)
    · change i ^ (k + l).val = i ^ k.val * i ^ l.val
      exact pow_val_add_eq' hn k l
    · change j * i ^ (l - k).val = i ^ k.val * (j * i ^ l.val)
      symm
      calc
        i ^ k.val * (j * i ^ l.val) = (i ^ k.val * j) * i ^ l.val := by rw [mul_assoc]
        _ = (j * i ^ (-(k.val : ℤ))) * i ^ l.val := by rw [pow_mul_rel' hrel k.val]
        _ = j * (i ^ (-(k.val : ℤ)) * i ^ (l.val : ℤ)) := by rw [mul_assoc, zpow_natCast]
        _ = j * i ^ ((l.val : ℤ) - (k.val : ℤ)) := by
          rw [← zpow_add]
          congr 2
          ring
        _ = j * i ^ (l - k).val := by rw [pow_val_sub_zpow' hn k l]
    · change j * i ^ (k + l).val = (j * i ^ k.val) * i ^ l.val
      rw [pow_val_add_eq' hn]
      simp [mul_assoc]
    · change i ^ (((2 : ZMod 4) + l - k).val) = (j * i ^ k.val) * (j * i ^ l.val)
      symm
      calc
        (j * i ^ k.val) * (j * i ^ l.val) = j * (i ^ k.val * j) * i ^ l.val := by group
        _ = j * (j * i ^ (-(k.val : ℤ))) * i ^ l.val := by rw [pow_mul_rel' hrel k.val]
        _ = (j * j) * (i ^ (-(k.val : ℤ)) * i ^ (l.val : ℤ)) := by
          rw [zpow_natCast]
          group
        _ = i ^ 2 * (i ^ (-(k.val : ℤ)) * i ^ (l.val : ℤ)) := by rw [hjj, pow_two]
        _ = i ^ 2 * i ^ ((l.val : ℤ) - (k.val : ℤ)) := by
          rw [← zpow_add]
          congr 2
          ring
        _ = i ^ 2 * i ^ (l - k).val := by rw [pow_val_sub_zpow' hn k l]
        _ = i ^ ((2 : ZMod 4) + (l - k)).val := by
          simpa only [show (2 : ZMod 4).val = 2 by decide] using
            (pow_val_add_eq' hn (2 : ZMod 4) (l - k)).symm
        _ = i ^ ((2 : ZMod 4) + l - k).val := by
          congr 2
          ring

private lemma quatHom_injective {A : Type*} [Group A] [Finite A] (i j : A) (hn : orderOf i = 4)
    (hrel : j * i * j⁻¹ = i⁻¹) (hjj : j * j = i * i) (hj : j ∉ zpowers i) :
    Function.Injective (quatHom i j hn hrel hjj) := by
  have hpows {k l : ZMod 4} (h : i ^ k.val = i ^ l.val) : k = l := by
    apply ZMod.val_injective
    exact pow_injOn_Iio_orderOf (x := i)
      (by simpa [hn] using k.val_lt)
      (by simpa [hn] using l.val_lt) h
  rintro (k | k) (l | l) h
  · change i ^ k.val = i ^ l.val at h
    congr 1
    exact hpows h
  · exfalso
    change i ^ k.val = j * i ^ l.val at h
    apply hj
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(k.val : ℤ) - (l.val : ℤ), ?_⟩
    calc
      i ^ ((k.val : ℤ) - (l.val : ℤ)) = i ^ (k.val : ℤ) * i ^ (-(l.val : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add]
      _ = i ^ k.val * (i ^ l.val)⁻¹ := by
        rw [zpow_natCast, zpow_neg, zpow_natCast]
      _ = (j * i ^ l.val) * (i ^ l.val)⁻¹ := by rw [h]
      _ = j := by group
  · exfalso
    change j * i ^ k.val = i ^ l.val at h
    apply hj
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(l.val : ℤ) - (k.val : ℤ), ?_⟩
    calc
      i ^ ((l.val : ℤ) - (k.val : ℤ)) = i ^ (l.val : ℤ) * i ^ (-(k.val : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add]
      _ = i ^ l.val * (i ^ k.val)⁻¹ := by
        rw [zpow_natCast, zpow_neg, zpow_natCast]
      _ = (j * i ^ k.val) * (i ^ k.val)⁻¹ := by rw [h]
      _ = j := by group
  · change j * i ^ k.val = j * i ^ l.val at h
    congr 1
    apply hpows
    exact mul_left_cancel h

theorem exists_mulEquiv_quaternion {A : Type*} [Group A] [Finite A] (i j : A)
    (hcard : Nat.card A = 8) (hn : orderOf i = 4) (hrel : j * i * j⁻¹ = i⁻¹)
    (hjj : j * j = i * i) (hj : j ∉ zpowers i) : Nonempty (A ≃* QuaternionGroup 2) := by
  have hinj := quatHom_injective i j hn hrel hjj hj
  have hQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hbij : Function.Bijective (quatHom i j hn hrel hjj) :=
    hinj.bijective_of_nat_card_le (by rw [hcard, hQ])
  exact ⟨(MulEquiv.ofBijective (quatHom i j hn hrel hjj) hbij).symm⟩

theorem sharp3_of_free {Γ Ω : Type*} [Group Γ] [Finite Γ] [Finite Ω] [MulAction Γ Ω]
    (hΓ : Nat.card Γ = 720) (hΩ : Nat.card Ω = 10) (p : Fin 3 → Ω) (hp : Function.Injective p)
    (hfree : ∀ g : Γ, (∀ i, g • p i = p i) → g = 1) :
    ∀ a b : Fin 3 → Ω, Function.Injective a → Function.Injective b →
      ∃! g : Γ, ∀ i, g • a i = b i := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  let F : Γ → (Fin 3 ↪ Ω) := fun g => ⟨fun i => g • p i, fun i j h => hp (MulAction.injective g h)⟩
  have hF : Function.Injective F := by
    intro g g' h
    have h' : ∀ i, g • p i = g' • p i := fun i => congrArg (fun e : Fin 3 ↪ Ω => e i) h
    have : g⁻¹ * g' = 1 := hfree _ (fun i => by
      rw [mul_smul, ← h' i, inv_smul_smul])
    exact inv_mul_eq_one.1 this
  have hE : Nat.card (Fin 3 ↪ Ω) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, hΩ]
    decide
  have hbij : Function.Bijective F := hF.bijective_of_nat_card_le (by rw [hE, hΓ])
  have hsurj : ∀ e : Fin 3 ↪ Ω, ∃ g : Γ, ∀ i, g • p i = e i := by
    intro e
    obtain ⟨g, hg⟩ := hbij.2 e
    exact ⟨g, fun i => congrArg (fun e : Fin 3 ↪ Ω => e i) hg⟩
  intro a b ha hb
  obtain ⟨ga, hga⟩ := hsurj ⟨a, ha⟩
  obtain ⟨gb, hgb⟩ := hsurj ⟨b, hb⟩
  have hga' : ∀ i, ga • p i = a i := fun i => hga i
  have hgb' : ∀ i, gb • p i = b i := fun i => hgb i
  refine ⟨gb * ga⁻¹, fun i => ?_, ?_⟩
  · calc (gb * ga⁻¹) • a i = (gb * ga⁻¹) • (ga • p i) := by rw [hga' i]
      _ = gb • p i := by rw [smul_smul, inv_mul_cancel_right]
      _ = b i := hgb' i
  · intro g hg
    have h1 : F (g * ga) = F gb := by
      apply DFunLike.ext
      intro i
      show (g * ga) • p i = gb • p i
      rw [mul_smul, hga' i, hg i, hgb' i]
    have := hF h1
    calc g = g * ga * ga⁻¹ := by group
      _ = gb * ga⁻¹ := by rw [this]

end CFSG.Quasithin
