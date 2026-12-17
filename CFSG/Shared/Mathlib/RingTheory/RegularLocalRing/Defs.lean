module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG
open scoped commutatorElement
variable {k : Type} [Field k]

public theorem eq_zero_or_one_of_card_two [Finite k] (hk : Nat.card k = 2) (c : k) :
    c = 0 ∨ c = 1 := by
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : k)).1 hk
  by_cases hc : c = 0
  · exact Or.inl hc
  · exact Or.inr ((huniq c hc).trans (huniq 1 one_ne_zero).symm)

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16k_eq_zero_or_one {K : Type} [Field K] [Fintype K] (hK : Fintype.card K = 2)
    (s : K) : s = 0 ∨ s = 1 := by
  classical
  have hcard : ({0, 1} : Finset K).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have huniv : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, hK])
  have : s ∈ ({0, 1} : Finset K) := by rw [huniv]; exact Finset.mem_univ s
  simpa using this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG

public theorem eq_or_eq_sq_of_root {F : Type*} [Field F] {ω t : F} (hω : ω ^ 2 + ω + 1 = 0)
    (ht : t ^ 2 + t + 1 = 0) : t = ω ∨ t = ω ^ 2 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have : (t - ω) * (t - ω ^ 2) = 0 := by
    linear_combination ht - t * hω + h3
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

end CFSG

namespace CFSG.ClassicalInvolution.RouteD.TWZ
open scoped MatrixGroups
variable {F : Type*} [Field F]

public theorem exists_sq_add_sq [Finite F] (hodd : Odd (Nat.card F)) (c : F) :
    ∃ a b : F, a ^ 2 + b ^ 2 = c := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := F)
    (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C c)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by decide) _)
    (by rw [← Nat.card_eq_fintype_card]; exact Nat.odd_iff.mp hodd)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at hab
  exact ⟨a, b, by linear_combination hab⟩

end CFSG.ClassicalInvolution.RouteD.TWZ

namespace CFSG.ClassicalInvolution.Q3.TL4.MF163
open Matrix
variable {K : Type*} [Field K]

public theorem traceless_anticomm {B N : Matrix (Fin 2) (Fin 2) K} (hB : B.trace = 0)
    (hN : N.trace = 0) :
    B * N + N * B = (B * N).trace • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [Matrix.trace_fin_two] at hB hN
  have hB' : B 1 1 = -B 0 0 := by linear_combination hB
  have hN' : N 1 1 = -N 0 0 := by linear_combination hN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, hB', hN'] <;> ring

end CFSG.ClassicalInvolution.Q3.TL4.MF163

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public lemma sp4e0_exists_ne_zero_one {F : Type} [Field F] [Finite F] (h4 : 4 ≤ Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  by_contra h
  push Not at h
  have huniv : (Finset.univ : Finset F) ⊆ ({0, 1} : Finset F) := by
    intro a _
    by_cases h0 : a = 0
    · simp [h0]
    · simp [h a h0]
  have hcard : Fintype.card F ≤ 2 := by
    have := Finset.card_le_card huniv
    rw [Finset.card_univ] at this
    simpa using this
  have h4' : 4 ≤ Fintype.card F := by
    rwa [Nat.card_eq_fintype_card] at h4
  omega

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LocalAnalysis.ComponentInitial.ProjectiveGeometry
variable {K : Type*} [Field K] {n : ℕ}

public theorem single_ne_zero (i : Fin n) : (Pi.single i (1 : K) : Fin n → K) ≠ 0 := fun h =>
  one_ne_zero (Pi.single_eq_zero_iff.mp h)

end CFSG.LocalAnalysis.ComponentInitial.ProjectiveGeometry
