module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.RingTheory.OreLocalization.Ring`

Lemmas about notions from `Mathlib.RingTheory.OreLocalization.Ring` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem sum_pow_card_sub_one (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∑ x : K, x ^ (Fintype.card K - 1) = -1 := by
  have hn : 0 < Fintype.card K - 1 := by
    have := Fintype.one_lt_card (α := K)
    omega
  let φ : Kˣ ↪ K := ⟨fun x => x, Units.val_injective⟩
  have hmap : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ]
    constructor
    · rintro ⟨a, rfl⟩ hx
      exact a.ne_zero hx
    · intro hx
      exact ⟨Units.mk0 x hx, rfl⟩
  calc ∑ x : K, x ^ (Fintype.card K - 1)
      = ∑ x ∈ Finset.univ \ {(0 : K)}, x ^ (Fintype.card K - 1) := by
        rw [← Finset.sum_sdiff ({0} : Finset K).subset_univ, Finset.sum_singleton,
          zero_pow hn.ne', add_zero]
    _ = ∑ x : Kˣ, ((x : K) ^ (Fintype.card K - 1)) := by
        simp [φ, ← hmap, Finset.univ.sum_map φ]
    _ = -1 := by
        rw [FiniteField.sum_pow_units K (Fintype.card K - 1)]
        simp

section

open Matrix
variable {F : Type*} [Field F] {p : ℕ}

theorem geom_sum_fin_eq_zero {u : F} (hu : u ^ p = 1) (hu1 : u ≠ 1) :
    ∑ k : Fin p, u ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => u ^ k) p]
  have h := geom_sum_mul u p
  rw [hu, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu1)

end

section

open Matrix Module
variable {F : Type} [Field F]

theorem sign_pattern (h2 : (2 : F) ≠ 0) (a : Fin 4 → F) (ha : ∀ k, a k = 1 ∨ a k = -1)
    (hprod : ∏ k, a k = -1) :
    ∃ (ε : F) (i : Fin 4), (ε = 1 ∨ ε = -1) ∧ ∀ k, ε * a k = if k = i then -1 else 1 := by
  rw [Fin.prod_univ_four] at hprod
  rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> rcases ha 2 with h2' | h2' <;>
    rcases ha 3 with h3 | h3 <;> rw [h0, h1, h2', h3] at hprod <;>
    first
    | exact absurd (by linear_combination hprod : (2 : F) = 0) h2
    | (refine ⟨1, 0, Or.inl rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨1, 1, Or.inl rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨1, 2, Or.inl rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨1, 3, Or.inl rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨-1, 0, Or.inr rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨-1, 1, Or.inr rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨-1, 2, Or.inr rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3]; done)
    | (refine ⟨-1, 3, Or.inr rfl, fun k => ?_⟩; fin_cases k <;> simp [h0, h1, h2', h3])

end

section

lemma hermTools_form_sumR {E V ι : Type} [Field E] [AddCommGroup V] [Module E V]
    (H : V → V → E)
    (haddR : ∀ x y z, H x (y + z) = H x y + H x z)
    (hsmulR : ∀ (c : E) x y, H x (c • y) = c * H x y)
    (x : V) (s : Finset ι) (f : ι → E) (v : ι → V) :
    H x (∑ i ∈ s, f i • v i) = ∑ i ∈ s, f i * H x (v i) := by
  classical
  refine Finset.induction_on s ?base ?step
  · have h0 : H x 0 = 0 := by
      have h := hsmulR 0 x (0 : V)
      simpa using h
    simpa using h0
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, haddR, hsmulR, ih]

end

end CFSG
