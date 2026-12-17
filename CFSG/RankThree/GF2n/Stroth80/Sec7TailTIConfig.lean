module

public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

public section

namespace CFSG.RankThree.GF2n.Stroth80

open Subgroup

variable {X : Type*} [Group X]

@[expose] def NormIn (H V : Subgroup X) : Subgroup X := H ⊓ normalizer (V : Set X)

theorem mem_NormIn {H V : Subgroup X} {x : X} :
    x ∈ NormIn H V ↔ x ∈ H ∧ x ∈ normalizer (V : Set X) := Iff.rfl

structure TIConfig (H V N : Subgroup X) : Prop where
  V_le : V ≤ H
  V_ne_bot : V ≠ ⊥
  V_pgroup : IsPGroup 2 V
  V_comm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x
  ti : ∀ g : X, ∀ x ∈ V, x ≠ 1 → g * x * g⁻¹ ∈ V → g ∈ normalizer (V : Set X)
  N_le : N ≤ NormIn H V
  N_normal : ∀ k ∈ NormIn H V, k ∈ normalizer (N : Set X)
  N_pgroup : IsPGroup 2 N
  pcore_le : ∀ P : Subgroup X, P ≤ NormIn H V → (∀ k ∈ NormIn H V, k ∈ normalizer (P : Set X)) →
    IsPGroup 2 P → P ≤ N
  cent_le : ∀ k ∈ NormIn H V, (∀ n ∈ N, k * n = n * k) → k ∈ N
  VN_comm : ∀ x ∈ V, ∀ n ∈ N, x * n = n * x
  maxAb : ∀ A : Subgroup X, V ≤ A → A ≤ NormIn H V →
    (∀ k ∈ NormIn H V, k ∈ normalizer (A : Set X)) → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) → A = V

namespace TIConfig

variable [Finite X] {H V N : Subgroup X}

@[expose] def cenIn (P : Subgroup X) : Subgroup X := (Subgroup.center P).map P.subtype

omit [Finite X] in
theorem mem_cenIn {P : Subgroup X} {z : X} :
    z ∈ cenIn P ↔ z ∈ P ∧ ∀ s ∈ P, z * s = s * z := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun s hs => ?_⟩
    have := Subgroup.mem_center_iff.mp hy ⟨s, hs⟩
    exact congrArg Subtype.val this.symm
  · rintro ⟨hzP, hz⟩
    refine ⟨⟨z, hzP⟩, Subgroup.mem_center_iff.mpr fun s => ?_, rfl⟩
    exact Subtype.ext (hz s s.2).symm

omit [Finite X] in
theorem V_le_N (h : TIConfig H V N) : V ≤ N :=
  h.pcore_le V (fun _x hx => ⟨h.V_le hx, Subgroup.le_normalizer hx⟩)
    (fun _k hk => hk.2) h.V_pgroup


omit [Finite X] in
theorem conj_mem_cenIn {P : Subgroup X} {k z : X} (hk : k ∈ normalizer (P : Set X))
    (hz : z ∈ cenIn P) : k * z * k⁻¹ ∈ cenIn P := by
  obtain ⟨hzN, hzc⟩ := mem_cenIn.1 hz
  refine mem_cenIn.2 ⟨uq_conj_mem hk hzN, fun s hs => ?_⟩
  have hs' : k⁻¹ * s * k ∈ P := by
    have := uq_conj_mem ((normalizer (P : Set X)).inv_mem hk) hs
    simpa using this
  have h1 := hzc _ hs'
  calc k * z * k⁻¹ * s = k * (z * (k⁻¹ * s * k)) * k⁻¹ := by group
    _ = k * ((k⁻¹ * s * k) * z) * k⁻¹ := by rw [h1]
    _ = s * (k * z * k⁻¹) := by group

theorem exists_ne_one_mem_cenIn {p : ℕ} [Fact p.Prime] {S : Subgroup X} (hS : IsPGroup p S)
    (hne : S ≠ ⊥) : ∃ z ∈ cenIn S, z ≠ 1 := by
  have : Nontrivial S := (Subgroup.nontrivial_iff_ne_bot S).mpr hne
  have := hS.center_nontrivial
  obtain ⟨c, hc⟩ := exists_ne (1 : Subgroup.center S)
  refine ⟨(c : S), ⟨c, c.2, rfl⟩, ?_⟩
  intro h
  apply hc
  apply Subtype.ext
  apply Subtype.ext
  exact h

theorem cenIn_N_eq (h : TIConfig H V N) : cenIn N = V := by
  have hVN := h.V_le_N
  have hVc : V ≤ cenIn N := fun x hx => mem_cenIn.2 ⟨hVN hx, fun s hs => h.VN_comm x hx s hs⟩
  refine le_antisymm ?_ hVc
  refine (h.maxAb (cenIn N) hVc (fun x hx => h.N_le (mem_cenIn.1 hx).1) ?_ ?_).le
  · intro k hk
    exact mem_normalizer_of_forall fun z hz => conj_mem_cenIn (h.N_normal k hk) hz
  · intro x hx y hy
    exact (mem_cenIn.1 hx).2 y (mem_cenIn.1 hy).1

omit [Finite X] in
theorem N_le_of_maximal (h : TIConfig H V N) {Y S : Subgroup X} (hNY : N ≤ Y)
    (hYK : Y ≤ NormIn H V) (hSY : S ≤ Y) (hSp : IsPGroup 2 S)
    (hS : ∀ T : Subgroup X, T ≤ Y → IsPGroup 2 T → S ≤ T → T = S) : N ≤ S := by
  have hNS : IsPGroup 2 (N ⊔ S : Subgroup X) :=
    IsPGroup.to_sup_of_normal_left' h.N_pgroup hSp (fun s hs => h.N_normal s (hYK (hSY hs)))
  have h1 := hS (N ⊔ S) (sup_le hNY hSY) hNS le_sup_right
  exact le_sup_left.trans h1.le

theorem cenIn_le_V (h : TIConfig H V N) {Y S : Subgroup X} (hNY : N ≤ Y)
    (hYK : Y ≤ NormIn H V) (hSY : S ≤ Y) (hSp : IsPGroup 2 S)
    (hS : ∀ T : Subgroup X, T ≤ Y → IsPGroup 2 T → S ≤ T → T = S) : cenIn S ≤ V := by
  have hNS := h.N_le_of_maximal hNY hYK hSY hSp hS
  intro z hz
  obtain ⟨hzS, hzc⟩ := mem_cenIn.1 hz
  have hzN : z ∈ N := h.cent_le z (hYK (hSY hzS)) (fun n hn => hzc n (hNS hn))
  have : z ∈ cenIn N := mem_cenIn.2 ⟨hzN, fun n hn => hzc n (hNS hn)⟩
  rwa [h.cenIn_N_eq] at this

end TIConfig

end CFSG.RankThree.GF2n.Stroth80
