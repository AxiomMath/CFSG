module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Even`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Even` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem add_of_hom {H : Type*} [Group H] {P A : Subgroup H} {M : Type*} [AddCommGroup M]
    (f : Multiplicative M →* P) (X : M → A)
    (hf : ∀ c : M, ((f (Multiplicative.ofAdd c) : P) : H) = (X c : H)) :
    ∀ c d : M, X (c + d) = X c * X d := by
  intro c d
  apply Subtype.ext
  have h1 := hf (c + d)
  rw [ofAdd_add, map_mul, Subgroup.coe_mul, hf c, hf d] at h1
  exact h1.symm

theorem zpow_mem_iff_even {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hxH : x ∉ H) (hx2 : x ^ 2 ∈ H) (i : ℤ) :
    x ^ i ∈ H ↔ Even i := by
  rcases Int.even_or_odd' i with ⟨k, hk | hk⟩
  · rw [hk]
    have hxk : x ^ ((2 : ℤ) * k) = (x ^ (2 : ℤ)) ^ k := zpow_mul x 2 k
    rw [hxk]
    exact ⟨fun _ => even_two_mul k, fun _ =>
      (by simpa [zpow_natCast] using H.zpow_mem hx2 k)⟩
  · rw [hk]
    have h1 : (x ^ (2 : ℤ)) ^ k * x = x ^ ((2 : ℤ) * k + 1) := by
      calc (x ^ (2 : ℤ)) ^ k * x = x ^ ((2 : ℤ) * k) * x := by rw [← zpow_mul]
        _ = x ^ ((2 : ℤ) * k) * x ^ (1 : ℤ) := by rw [zpow_one]
        _ = x ^ ((2 : ℤ) * k + 1) := (zpow_add _ _ _).symm
    constructor
    · intro hmem
      have hk2 : (x ^ (2 : ℤ)) ^ k ∈ H := by
        simpa [zpow_natCast] using H.zpow_mem hx2 k
      have hxeq : x = ((x ^ (2 : ℤ)) ^ k)⁻¹ * x ^ ((2 : ℤ) * k + 1) := by
        rw [← h1]
        group
      exfalso
      exact hxH (by rw [hxeq]; exact H.mul_mem (H.inv_mem hk2) hmem)
    · intro hEven
      exact absurd hEven (Int.not_even_iff_odd.mpr ⟨k, rfl⟩)

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} {G' : Type*} [Group G] [Group G'] {N : Subgroup G} {W : Subgroup G'} {ψ : ↥N ≃* ↥W}

theorem exists_elt (ψ : ↥N ≃* ↥W) {a' : G'} (ha' : a' ∈ W) :
    ∃ (a : G) (ha : a ∈ N), ((ψ ⟨a, ha⟩ : ↥W) : G') = a' :=
  ⟨((ψ.symm ⟨a', ha'⟩ : ↥N) : G), (ψ.symm ⟨a', ha'⟩).2, by simp⟩

end

section

variable {Γ : Type*} [Group Γ] {F : Subgroup Γ} {X : Type*} [Group X]

theorem eq_one_of_equiv_central (e : ↥F ≃* X)
    (hZ : ∀ x : X, (∀ y : X, x * y = y * x) → x = 1) :
    ∀ g ∈ F, (∀ x ∈ F, g * x = x * g) → g = 1 := by
  intro g hg h
  have h1 := hZ (e ⟨g, hg⟩) fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    exact congrArg e (Subtype.ext (h x hx))
  have h2 : (⟨g, hg⟩ : ↥F) = 1 := e.injective (h1.trans (map_one e).symm)
  exact congrArg Subtype.val h2

end

section

theorem ggK1Bv_witness_subgroup {G H : Type} [Group G] [Group H] {A : Subgroup G}
    (φ : ↥A ≃* H) {p : ℕ} (h : ∃ t a : H, t ^ p = 1 ∧ a * t ≠ t * a) :
    ∃ t ∈ A, t ^ p = 1 ∧ ∃ a ∈ A, a * t ≠ t * a := by
  obtain ⟨t, a, ht, hne⟩ := h
  refine ⟨(φ.symm t : G), (φ.symm t).2, ?_, (φ.symm a : G), (φ.symm a).2, ?_⟩
  · rw [← Subgroup.coe_pow, ← map_pow φ.symm t p, ht, map_one, Subgroup.coe_one]
  · intro hc
    apply hne
    have hc' : (φ.symm a) * (φ.symm t) = (φ.symm t) * (φ.symm a) :=
      Subtype.ext (by simpa [Subgroup.coe_mul] using hc)
    have := congrArg φ hc'
    simpa [map_mul] using this

lemma mem_iff_of_restrict {G G' : Type*} [Group G] [Group G']
    {P A : Subgroup G} {P' A' : Subgroup G'} (hA : A ≤ P) (ψ : ↥P ≃* ↥P')
    (θ : ↥A ≃* ↥A') (hψ : ∀ a : ↥A, (ψ ⟨a, hA a.2⟩ : G') = θ a) (x : ↥P) :
    (x : G) ∈ A ↔ (ψ x : G') ∈ A' := by
  constructor
  · intro hx
    rw [show (ψ x : G') = θ ⟨x, hx⟩ from hψ ⟨x, hx⟩]
    exact (θ ⟨x, hx⟩).2
  · intro hx
    let a : ↥A := θ.symm ⟨(ψ x : G'), hx⟩
    have ha : (ψ ⟨a, hA a.2⟩ : G') = (ψ x : G') := by
      rw [hψ a]
      exact congrArg Subtype.val (θ.apply_symm_apply _)
    have hxeq : (⟨a, hA a.2⟩ : ↥P) = x := ψ.injective (Subtype.ext ha)
    have hxa : (x : G) = (a : G) := by rw [← hxeq]
    rw [hxa]
    exact a.2

theorem trivial_centre_of_mulEquiv {Y : Type*} [Group Y] {L : Subgroup Y} {M : Type*} [Group M]
    (e : ↥L ≃* M) (hM : ∀ x : M, (∀ y, y * x = x * y) → x = 1) :
    ∀ x ∈ L, (∀ y ∈ L, y * x = x * y) → x = 1 := by
  intro x hx hc
  have h1 : e ⟨x, hx⟩ = 1 := by
    refine hM _ fun y => ?_
    have hy := hc (e.symm y : ↥L) (e.symm y).2
    have h2 : (e.symm y) * (⟨x, hx⟩ : ↥L) = (⟨x, hx⟩ : ↥L) * (e.symm y) := Subtype.ext hy
    have h3 := congrArg e h2
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply] at h3
  have : (⟨x, hx⟩ : ↥L) = 1 := e.injective (by rw [h1, map_one])
  exact congrArg Subtype.val this

end

end CFSG
