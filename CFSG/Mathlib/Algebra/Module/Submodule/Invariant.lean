module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Order.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Submodule.Invariant`

Lemmas about notions from `Mathlib.Algebra.Module.Submodule.Invariant` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Submodule
variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

theorem map_coe_mul (a b : W ≃ₗ[K] W) (L : Submodule K W) :
    L.map ((a * b : W ≃ₗ[K] W) : W →ₗ[K] W) = (L.map (b : W →ₗ[K] W)).map (a : W →ₗ[K] W) := by
  rw [← Submodule.map_comp]
  rfl

end

section

lemma pair_span_lt_top {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) (v u : Fin n → K) :
    Submodule.span K ({v, u} : Set (Fin n → K)) < ⊤ := by
  classical
  have h := finrank_span_finset_le_card (R := K) ({v, u} : Finset (Fin n → K))
  have hcard : ({v, u} : Finset (Fin n → K)).card ≤ 2 := by
    simpa using Finset.card_insert_le v ({u} : Finset (Fin n → K))
  have hle : Set.finrank K ({v, u} : Set (Fin n → K)) ≤ 2 := by
    rw [← Finset.coe_pair]
    exact le_trans h hcard
  rw [lt_top_iff_ne_top]
  intro htop
  have h2 : Module.finrank K (⊤ : Submodule K (Fin n → K)) ≤ 2 := htop ▸ hle
  rw [finrank_top K (Fin n → K), Module.finrank_fin_fun] at h2
  omega

lemma span_plane_le_span_frame {F : Type} [Field F] {n : ℕ} {v w v' w' : Fin n → F} :
    Submodule.span F {v, w} ≤ Submodule.span F {v, w, v', w'} := by
  refine Submodule.span_mono ?_
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  tauto

section

open Subgroup Matrix
variable {r : ℕ} {K : Type} [Field K]

lemma span_four_lt_top (hr : 3 ≤ r) (x₁ x₂ x₃ x₄ : Fin r ⊕ Fin r → K) :
    Submodule.span K ({x₁, x₂, x₃, x₄} : Set (Fin r ⊕ Fin r → K)) < ⊤ := by
  classical
  have hle : Set.finrank K ({x₁, x₂, x₃, x₄} : Set (Fin r ⊕ Fin r → K)) ≤ 4 := by
    have h := finrank_span_finset_le_card (R := K)
      ({x₁, x₂, x₃, x₄} : Finset (Fin r ⊕ Fin r → K))
    have hcard : ({x₁, x₂, x₃, x₄} : Finset (Fin r ⊕ Fin r → K)).card ≤ 4 := by
      have h1 := Finset.card_insert_le x₁ ({x₂, x₃, x₄} : Finset (Fin r ⊕ Fin r → K))
      have h2 := Finset.card_insert_le x₂ ({x₃, x₄} : Finset (Fin r ⊕ Fin r → K))
      have h3 := Finset.card_insert_le x₃ ({x₄} : Finset (Fin r ⊕ Fin r → K))
      have h4 : ({x₄} : Finset (Fin r ⊕ Fin r → K)).card ≤ 1 := by simp
      omega
    simpa using le_trans h hcard
  rw [lt_top_iff_ne_top]
  intro htop
  have h2 : Module.finrank K (⊤ : Submodule K (Fin r ⊕ Fin r → K)) ≤ 4 := htop ▸ hle
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h2
  simp only [Fintype.card_sum, Fintype.card_fin] at h2
  omega

end

section

open scoped Matrix
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {d : ℕ}

omit [Fintype F] [CharP F 2] in
theorem top_ne_bot_of_pos (hd : 0 < d) : (⊤ : Submodule F (Fin d → F)) ≠ ⊥ := by
  intro h
  have h1 := congrArg (fun S : Submodule F (Fin d → F) => Module.finrank F S) h
  simp only [finrank_top, finrank_bot, Module.finrank_fin_fun] at h1
  omega

end

end

end CFSG

end

namespace CFSG.ComponentClassification.Burgoyne.Sp

public theorem eq_one_of_pow_char {E : Type*} [Field E] {ℓ : ℕ} [Fact ℓ.Prime] [CharP E ℓ] {x : Eˣ}
    (hx : x ^ ℓ = 1) : x = 1 := by
  apply Units.ext
  have h1 : ((x : E) - 1) ^ ℓ = 0 := by
    rw [sub_pow_char, one_pow, ← Units.val_pow_eq_pow_val, hx, Units.val_one, sub_self]
  rw [Units.val_one]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : ℓ.Prime).ne_zero |>.1 h1)

end CFSG.ComponentClassification.Burgoyne.Sp
