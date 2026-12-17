module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Cast.Lemmas
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Linear
public import Init.Data.Nat.Basic
public import Init.Data.RArray
public import Init.Data.Zero
public import Init.Grind.Lemmas
public import Init.Grind.Norm
public import Init.Grind.Ring.CommSolver
public import Init.Grind.Util
public import Init.GrindInstances.Ring.Int
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Int.Units`

Lemmas about notions from `Mathlib.Algebra.Ring.Int.Units` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem addMonoidHom_ext_single {m n : ℕ} {f g : (Fin m → ℤ) →+ (Fin n → ℤ)}
    (h : ∀ l, f (Pi.single l 1) = g (Pi.single l 1)) : f = g := by
  refine AddMonoidHom.functions_ext _ f g fun l x => ?_
  have hx : (Pi.single l x : Fin m → ℤ) = x • Pi.single l 1 := by
    ext j
    by_cases hj : j = l
    · subst hj; simp
    · simp [hj]
  rw [hx, map_zsmul, map_zsmul, h l]

theorem eq_of_support {m : ℕ} {γ : Fin m → ℤ} {i j : Fin m} (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → γ l = 0) : γ = γ i • Pi.single i 1 + γ j • Pi.single j 1 := by
  funext l
  by_cases hi : l = i
  · subst hi
    simp [hij]
  · by_cases hj : l = j
    · subst hj
      simp [hi]
    · simp [hi, hj, h l hi hj]

section

variable {N : ℕ}

theorem eq_of_support_self {γ : Fin N → ℤ} {k : Fin N} (h : ∀ l, l ≠ k → γ l = 0) :
    γ = γ k • Pi.single k 1 := by
  funext l
  by_cases hl : l = k
  · subst hl
    simp
  · simp [hl, h l hl]

end

section

variable {n : ℕ}

theorem single_add_single_apply_left {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    (Pi.single i a + Pi.single j b : Fin n → ℤ) i = a := by
  rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]

theorem single_add_single_apply_of_ne {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (a b : ℤ) :
    (Pi.single i a + Pi.single j b : Fin n → ℤ) k = 0 := by
  simp [hki, hkj]

end

section

theorem ggDPair_apply_right {k : ℕ} {a b : Fin k} (hab : a ≠ b) (s t : ℤ) :
    (Pi.single a s + Pi.single b t : Fin k → ℤ) b = t := by
  simp [hab.symm]

theorem neg_one_cube : (-1 : ℤˣ) ^ 3 = -1 := by
  decide

lemma one_ne_neg_one_units : (1 : ℤˣ) ≠ -1 := by decide

theorem single_one_injective {n : ℕ} : Function.Injective (fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [Ne.symm hij] at this

theorem single_sub_single_inj {ι : Type*} [DecidableEq ι] {i j i' j' : ι} (hij : i ≠ j)
    (h : (Pi.single i 1 - Pi.single j 1 : ι → ℤ) = Pi.single i' 1 - Pi.single j' 1) :
    i = i' ∧ j = j' := by
  have h₁ := congrFun h i
  have h₂ := congrFun h j
  simp only [Pi.sub_apply, Pi.single_apply] at h₁ h₂
  grind

theorem symCentShapes_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

lemma teNV_apply_nsmul_add {ι : Type} (i : ι) (a b : ℕ) (x y : ι → ℤ) :
    (a • x + b • y) i = (a : ℤ) * x i + (b : ℤ) * y i := by
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [nsmul_eq_mul, nsmul_eq_mul]

end

end CFSG
