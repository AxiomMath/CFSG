module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.IncMatrix`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.IncMatrix` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_M3 : Nat.card (Matrix (Fin 3) (Fin 3) (ZMod 2)) = 512 := by
  change Nat.card (Fin 3 → Fin 3 → ZMod 2) = 512
  simp

open scoped Matrix in
theorem mat_ext {M N : Matrix (Fin 6) (Fin 6) (ZMod 2)} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

open Matrix in
theorem matrix_ext {A B : Matrix (Fin 3) (Fin 3) (ZMod 2)} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact h v)

theorem matrix_ext_mulVec {A B : Matrix (Fin 8) (Fin 8) (ZMod 2)}
    (h : ∀ v, A.mulVec v = B.mulVec v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact h v)

section

open Matrix
variable {n : ℕ}

theorem mat_ext_mulVec {B C : Matrix (Fin n) (Fin n) (ZMod 2)} (h : ∀ x, B *ᵥ x = C *ᵥ x) :
    B = C := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

end

section

open scoped Pointwise
variable {F : Type} [Field F]

theorem card_fixed_le [Finite F] {A : Matrix (Fin 2) (Fin 2) F} (hA : A ≠ 1) :
    Nat.card {w : Fin 2 → F // A.mulVec w = w} ≤ Nat.card F := by
  obtain ⟨i, j, hij⟩ : ∃ i j, (A - 1) i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    have : A - 1 = 0 := by ext i j; exact h i j
    exact sub_eq_zero.mp this
  have key : ∀ w : Fin 2 → F, A.mulVec w = w →
      (A - 1) i 0 * w 0 + (A - 1) i 1 * w 1 = 0 := by
    intro w hw
    have h1 : (A - 1).mulVec w = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw, sub_self]
    have h2 := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
  by_cases hq : (A - 1) i 1 = 0
  · have hp : (A - 1) i 0 ≠ 0 := by
      fin_cases j
      · exact hij
      · exact absurd hq hij
    have h0 : ∀ w : {w : Fin 2 → F // A.mulVec w = w}, (w : Fin 2 → F) 0 = 0 := by
      intro w
      have := key w w.2
      rw [hq, zero_mul, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hp
    refine Nat.card_le_card_of_injective (fun w => (w : Fin 2 → F) 1) ?_
    intro w w' h
    apply Subtype.ext
    ext k
    fin_cases k
    · simp [h0 w, h0 w']
    · exact h
  · have h1 : ∀ w : {w : Fin 2 → F // A.mulVec w = w},
        (w : Fin 2 → F) 1 = -((A - 1) i 0 * (w : Fin 2 → F) 0) / (A - 1) i 1 := by
      intro w
      have := key w w.2
      field_simp
      linear_combination this
    refine Nat.card_le_card_of_injective (fun w => (w : Fin 2 → F) 0) ?_
    intro w w' h
    apply Subtype.ext
    have h' : (w : Fin 2 → F) 0 = (w' : Fin 2 → F) 0 := h
    ext k
    fin_cases k
    · exact h'
    · show (w : Fin 2 → F) 1 = (w' : Fin 2 → F) 1
      rw [h1 w, h1 w', h']

end

section

theorem ggLK_left_of_right {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ}
    (hT : T.transpose = T) {p : ℕ} {v : Fin n → ZMod p}
    (hv : ∀ i, ∑ j, (T i j : ZMod p) * v j = 0) (j : Fin n) :
    ∑ i, v i * (T i j : ZMod p) = 0 := by
  rw [← hv j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : T i j = T j i := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hT j) i
  rw [mul_comm, h]

theorem ggLK_transport {ι : Type} [Fintype ι] {C : Matrix ι ι ℤ} {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℤ} (e : Fin n ≃ ι) (he : ∀ i j, C (e i) (e j) = T i j)
    {p : ℕ} {κ : ι → ZMod p} (hκ : ∀ i, ∑ j, (C i j : ZMod p) * κ j = 0) (i : Fin n) :
    ∑ j, (T i j : ZMod p) * κ (e j) = 0 := by
  rw [← hκ (e i)]
  exact Fintype.sum_equiv e _ _ fun j => by rw [he]

end

end CFSG
