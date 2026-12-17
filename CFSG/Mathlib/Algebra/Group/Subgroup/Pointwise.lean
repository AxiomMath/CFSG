module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.MonoidLocalization.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Pointwise`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Pointwise` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Pointwise in
theorem conj_mem_normalizer_smul {G : Type*} [Group G] {H : Subgroup G} {b : G}
    (hb : b ∈ Subgroup.normalizer (H : Set G)) (g : G) :
    g * b * g⁻¹ ∈ Subgroup.normalizer ((MulAut.conj g • H : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [MulAut.smul_def, MulAut.conj_inv_apply]
  rw [Subgroup.mem_normalizer_iff.mp hb (g⁻¹ * x * g)]
  constructor <;> intro hx <;> convert hx using 1 <;> group

open scoped commutatorElement Pointwise in
open MulAction in
theorem conj_smul_eq_map {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H.map (MulAut.conj g).toMonoidHom := rfl

open scoped Pointwise in
theorem l3syl_mem_conj_smul_iff {H : Type*} [Group H] {S : Subgroup H} {g x : H} :
    x ∈ MulAut.conj g • S ↔ g⁻¹ * x * g ∈ S := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp

open scoped Pointwise in
theorem smul_subgroup_eq_map {H : Type} [Group H] (ψ : MulAut H) (K : Subgroup H) : ψ • K = K.map ψ.toMonoidHom :=
  rfl

section

open Pointwise
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem mem_conj_inv_smul {g x : G} {X : Subgroup G} :
    x ∈ MulAut.conj g⁻¹ • X ↔ g * x * g⁻¹ ∈ X := by
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]

end

section

open Pointwise
variable {M : Type*} [Group M]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem centralizer_conj_smul (g : M) (K : Subgroup M) :
    Subgroup.centralizer ((MulAut.conj g • K : Subgroup M) : Set M)
      = MulAut.conj g • Subgroup.centralizer (K : Set M) := by
  ext x
  simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · intro h
    refine ⟨g⁻¹ * x * g, ?_, by simp [MulAut.conj]; group⟩
    intro k hk
    have hx := h (g * k * g⁻¹) ((Subgroup.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨k, hk, by simp [MulAut.conj]⟩)
    calc k * (g⁻¹ * x * g) = g⁻¹ * ((g * k * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * (g * k * g⁻¹)) * g := by rw [hx]
      _ = (g⁻¹ * x * g) * k := by group
  · rintro ⟨y, hy, rfl⟩ k hk
    obtain ⟨k', hk', rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hk
    have hy' := Subgroup.mem_centralizer_iff.1 hy k' hk'
    simp only [MulAut.smul_def, MulAut.conj_apply]
    calc (g * k' * g⁻¹) * (g * y * g⁻¹) = g * (k' * y) * g⁻¹ := by group
      _ = g * (y * k') * g⁻¹ := by rw [hy']
      _ = (g * y * g⁻¹) * (g * k' * g⁻¹) := by group

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_smul_eq_of_mem_normalizer {W : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (W : Set G)) : MulAut.conj g • W = W := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  exact (Subgroup.mem_normalizer_iff''.mp hg x).symm

end

section

open scoped Pointwise in
theorem spUCited_pointwise_conj {G : Type} [Group G] (S : Subgroup G) (g : G) :
    MulAut.conj g • S = S.map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  rfl

section

open Pointwise
variable {A : Type*} [Group A] {W : Subgroup A}

end

section

open Pointwise
variable {G : Type*} [Group G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma toConjAct_smul_subgroup (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  rfl

end

section

open scoped Pointwise
variable {W : Type} [CommGroup W]

theorem smul_eq_of_le [Finite W] {s : MulAut W} {X : Subgroup W}
    (h : ∀ x ∈ X, s x ∈ X) : s • X = X := by
  refine Subgroup.eq_of_le_of_card_ge (fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact h x hx
  · exact Nat.card_le_card_of_injective
      (fun x : X => (⟨s x, Subgroup.smul_mem_pointwise_smul _ s X x.2⟩ : ↥(s • X)))
      fun a b hab => Subtype.ext (s.injective (congrArg Subtype.val hab))

end

section

open scoped Pointwise
variable {W : Type} [CommGroup W] [Finite W]

end

end

end CFSG
