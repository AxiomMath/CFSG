module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coset.Defs`

Lemmas about notions from `Mathlib.GroupTheory.Coset.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem mk_eq_base_iff {K : Type*} [Group K] {X : Subgroup K} (l : K) :
    ((l : K ⧸ X) = ((1 : K) : K ⧸ X)) ↔ l ∈ X := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]

open scoped Pointwise in
theorem mul_comm_of_le_normalizer {G : Type} [Group G] {A Q : Subgroup G}
    (hA : A ≤ Subgroup.normalizer (Q : Set G)) :
    (A : Set G) * (Q : Set G) = (Q : Set G) * (A : Set G) := by
  ext z
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩
    refine ⟨a * q * a⁻¹, ?_, a, ha, by group⟩
    exact (Subgroup.mem_normalizer_iff.1 (hA ha) q).1 hq
  · rintro ⟨q, hq, a, ha, rfl⟩
    refine ⟨a, ha, a⁻¹ * q * a, ?_, by group⟩
    have := (Subgroup.mem_normalizer_iff.1 (hA (A.inv_mem ha)) q).1 hq
    simpa using this

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem le_of_prod {P W W' : Subgroup G} (hprod : (P : Set G) = (W : Set G) * (W' : Set G)) :
    W' ≤ P := by
  intro x hx
  have : x ∈ (W : Set G) * (W' : Set G) := ⟨1, W.one_mem, x, hx, one_mul x⟩
  rw [← hprod] at this
  exact this

end

section

open scoped Pointwise in
theorem burnsideC5x_set_swap {G : Type} [Group G] {A B S : Subgroup G}
    (h : (S : Set G) = (A : Set G) * (B : Set G)) : (S : Set G) = (B : Set G) * (A : Set G) := by
  ext g
  constructor
  · intro hg
    have hg' : g⁻¹ ∈ (S : Set G) := S.inv_mem hg
    rw [h] at hg'
    obtain ⟨a, ha, b, hb, hab⟩ := hg'
    refine ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
    have hab' : a * b = g⁻¹ := hab
    have : g = (a * b)⁻¹ := by rw [hab']; simp
    rw [this, mul_inv_rev]
  · rintro ⟨b, hb, a, ha, rfl⟩
    have hA : a ∈ (S : Set G) := by rw [h]; exact ⟨a, ha, 1, B.one_mem, mul_one a⟩
    have hB : b ∈ (S : Set G) := by rw [h]; exact ⟨1, A.one_mem, b, hb, one_mul b⟩
    exact S.mul_mem hB hA

theorem caseU_subsingleton_quot {Q : Type} [Group Q] [Subsingleton Q] (N : Subgroup Q) :
    Subsingleton (Q ⧸ N) :=
  ⟨fun a b => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim u v]⟩

theorem ks12N_exists_mem_eq_mul {X : Type} [Group X] {Z : Subgroup X} {a b : X}
    (h : (a : X ⧸ Z) = b) : ∃ z ∈ Z, b = a * z :=
  ⟨a⁻¹ * b, QuotientGroup.eq.mp h, (mul_inv_cancel_left a b).symm⟩

open scoped Pointwise in
open scoped commutatorElement in
open Subgroup in
theorem r871swp_le_L {G : Type} [Group G] {S₁ S₂ L : Subgroup G}
    (hLset : (L : Set G) = (S₁ : Set G) * (S₂ : Set G)) : S₁ ≤ L ∧ S₂ ≤ L := by
  constructor
  · intro y hy
    change y ∈ (L : Set G)
    rw [hLset]
    exact ⟨y, hy, 1, S₂.one_mem, by simp⟩
  · intro y hy
    change y ∈ (L : Set G)
    rw [hLset]
    exact ⟨1, S₁.one_mem, y, hy, by simp⟩

theorem subsingleton_quot {G : Type*} [Group G] [Subsingleton G]
    (N : Subgroup G) : Subsingleton (G ⧸ N) := by
  change Subsingleton (Quotient (QuotientGroup.leftRel N))
  infer_instance

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem coe_mul_coe_of_le {H L : Subgroup G} (h : H ≤ L) : (L : Set G) * H = L := by
  ext x
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    exact L.mul_mem hl (h hk)
  · intro hx
    exact ⟨x, hx, 1, H.one_mem, mul_one x⟩

theorem coe_mul_coe_of_le' {H L : Subgroup G} (h : H ≤ L) : (H : Set G) * L = L := by
  ext x
  constructor
  · rintro ⟨k, hk, l, hl, rfl⟩
    exact L.mul_mem (h hk) hl
  · intro hx
    exact ⟨1, H.one_mem, x, hx, one_mul x⟩

end

end

end CFSG
