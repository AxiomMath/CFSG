module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Tactic.Abel

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Submodule.Map`

Lemmas about notions from `Mathlib.Algebra.Module.Submodule.Map` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_avg {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ} (hp : (p : K) ≠ 0)
    {g : V →ₗ[K] V} (hg : g ^ p = 1) {A B : Submodule K V} (hAB : A ≤ B)
    (hstep : ∀ b ∈ B, g b - b ∈ A) {b : V} (hb : b ∈ B) :
    ∃ a ∈ B, g a = a ∧ a - (p : K) • b ∈ A := by
  have hmem : ∀ j : ℕ, (g ^ j) b ∈ B ∧ (g ^ j) b - b ∈ A := by
    intro j
    induction j with
    | zero => exact ⟨by simpa using hb, by simp⟩
    | succ j ih =>
      have h1 : g ((g ^ j) b) - (g ^ j) b ∈ A := hstep _ ih.1
      have h2 : (g ^ (j + 1)) b = g ((g ^ j) b) := by rw [pow_succ', mul_apply_eq_comp]
      refine ⟨?_, ?_⟩
      · rw [h2]
        have : g ((g ^ j) b) = (g ((g ^ j) b) - (g ^ j) b) + (g ^ j) b := by abel
        rw [this]
        exact B.add_mem (hAB h1) ih.1
      · rw [h2]
        have : g ((g ^ j) b) - b = (g ((g ^ j) b) - (g ^ j) b) + ((g ^ j) b - b) := by abel
        rw [this]
        exact A.add_mem h1 ih.2
  set a : V := ∑ j ∈ Finset.range p, (g ^ j) b with ha
  have haB : a ∈ B := B.sum_mem fun j _ => (hmem j).1
  have hgsum : g a = a := by
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by
      have : p ≠ 0 := fun h0 => hp (by simp [h0])
      omega⟩
    have hpb : (g ^ p) b = b := by rw [hg]; rfl
    have h1 : g a = ∑ j ∈ Finset.range p, (g ^ (j + 1)) b := by
      rw [ha, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', mul_apply_eq_comp]
    rw [h1, ha, hn, Finset.sum_range_succ, Finset.sum_range_succ' (fun j => (g ^ j) b) n]
    have : (g ^ (n + 1)) b = (g ^ 0) b := by rw [← hn, hpb]; simp
    rw [this]
  have hdiff : a - (p : K) • b ∈ A := by
    have : a - (p : K) • b = ∑ j ∈ Finset.range p, ((g ^ j) b - b) := by
      rw [Finset.sum_sub_distrib, ha]
      simp [Nat.cast_smul_eq_nsmul K]
    rw [this]
    exact A.sum_mem fun j _ => (hmem j).2
  exact ⟨a, haB, hgsum, hdiff⟩

section

open Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {t : Module.End K V}

theorem pow_apply_mem {W : Submodule K V} (hW : ∀ x ∈ W, t x ∈ W) (n : ℕ) {x : V} (hx : x ∈ W) :
    (t ^ n) x ∈ W := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ ih

end

end CFSG
