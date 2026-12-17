module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
import Mathlib.GroupTheory.Perm.Closure

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.LinearIndependent.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.LinearIndependent.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem center5 : ∀ g : Equiv.Perm (Fin 5), g * Equiv.swap 0 1 = Equiv.swap 0 1 * g →
    g * finRotate 5 = finRotate 5 * g → g = 1 := by
  decide +kernel

theorem closure_S5 :
    Subgroup.closure ({finRotate 5, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 5))) = ⊤ := by
  have := Equiv.Perm.closure_cycle_adjacent_swap (σ := finRotate 5) isCycle_finRotate
    supportFinset_finRotate 0
  have h : Equiv.swap (0 : Fin 5) (finRotate 5 0) = Equiv.swap 0 1 := by decide
  rw [h] at this
  exact this

theorem closure_gens :
    Subgroup.closure ({finRotate 6, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 6))) = ⊤ := by
  have h := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by norm_num : 2 ≤ 6))
    (supportFinset_finRotate_of_le (by norm_num)) (0 : Fin 6)
  rwa [show finRotate 6 (0 : Fin 6) = 1 by decide] at h

theorem finRotate_three_inv_apply (i : Fin 3) :
    ((finRotate 3)⁻¹ : Equiv.Perm (Fin 3)) i = i - 1 := by
  fin_cases i <;> decide

section

open Matrix
variable {K : Type*} [Field K]

theorem linearIndependent_tail_pair {V : Type*} [AddCommGroup V] [Module K V] {a b c : V}
    (h : LinearIndependent K ![a, b, c]) : LinearIndependent K ![b, c] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have := Fintype.linearIndependent_iff.mp h ![0, s, t] (by simp [Fin.sum_univ_three, hst])
  exact ⟨this 1, this 2⟩

end

section

open Matrix
variable {p : ℕ}

theorem thmU_finRotate_eq_add_one [NeZero p] (b : Fin p) : finRotate p b = b + 1 :=
  finRotate_apply b

end

section

variable {F : Type*} {V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem dep_pair {x y : V} (hx : x ≠ 0) (hdep : ¬ LinearIndependent F ![x, y]) :
    ∃ c : F, y = c • x := by
  by_contra hno
  apply hdep
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by
    by_contra ht
    apply hno
    refine ⟨-(t⁻¹ * s), ?_⟩
    have h1 : t • y = -(s • x) := eq_neg_of_add_eq_zero_right hst
    calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (-(s • x)) := by rw [h1]
      _ = (-(t⁻¹ * s)) • x := by rw [smul_neg, smul_smul, neg_smul]
  have hs : s • x = 0 := by
    rw [ht, zero_smul, add_zero] at hst
    exact hst
  rcases smul_eq_zero.mp hs with hs0 | hs0
  · exact ⟨hs0, ht⟩
  · exact absurd hs0 hx

end

section

theorem finRotate_pow_self {p : ℕ} (hp : 2 ≤ p) : finRotate p ^ p = 1 := by
  have h := (isCycle_finRotate_of_le hp).orderOf
  rw [supportFinset_finRotate_of_le hp, Finset.card_univ, Fintype.card_fin] at h
  rw [← pow_orderOf_eq_one (finRotate p), h]

section

open Module
variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {v : V} {w : V} {z : V} (hli : LinearIndependent F ![v, w, z])

include hli in
theorem pair_li : LinearIndependent F ![v, w] := by
  have := hli.comp (fun i : Fin 2 => (Fin.castSucc i : Fin 3)) (Fin.castSucc_injective 2)
  convert this using 1
  ext i
  fin_cases i <;> rfl

end

section

open Module
variable {K : Type*} [Field K] {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]

omit [FiniteDimensional K N] in
theorem linearIndependent_pair_of_triple₀₂ {a b c : N} (h : LinearIndependent K ![a, b, c]) :
    LinearIndependent K ![a, c] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [Fintype.linearIndependent_iff] at h
  have := h ![s, 0, t] (by simpa [Fin.sum_univ_three] using hst)
  exact ⟨by simpa using this 0, by simpa using this 2⟩

end

section

open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [CharP K 2]

omit [CharP K 2] in
theorem linearIndependent_pair_swap {x y : V} (h : LinearIndependent K ![x, y]) :
    LinearIndependent K ![y, x] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h t s (by rw [add_comm]; exact hst)
  exact ⟨this.2, this.1⟩

end

section

open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N]

omit [Finite K'] [FiniteDimensional K' N] [CharP K' 2] in
theorem cpl_pair_smul {u v : N} (h : LinearIndependent K' ![u, v]) {μ : K'}
    (hμ : μ ≠ 0) : LinearIndependent K' ![u, μ • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have h' := h s (t * μ) (by rw [mul_smul]; exact hst)
  exact ⟨h'.1, (mul_eq_zero.mp h'.2).resolve_right hμ⟩

end

end

end CFSG
