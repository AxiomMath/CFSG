module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.BilinearForm.Properties`

Lemmas about notions from `Mathlib.LinearAlgebra.BilinearForm.Properties` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem even_finrank_of_alt_nondegenerate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    Even (Module.finrank K V) := by
  classical
  let P : ℕ → Prop := fun n => ∃ U : Submodule K V, U ≤ B.orthogonal U ∧ Module.finrank K U = n
  have hP0 : P 0 := ⟨⊥, bot_le, finrank_bot K V⟩
  obtain ⟨U, hUiso, hUm⟩ : P (Nat.findGreatest P (Module.finrank K V)) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hmax : B.orthogonal U ≤ U := by
    intro x hx
    by_contra hxU
    have hx0 : x ≠ 0 := fun h => hxU (h ▸ U.zero_mem)
    have hiso : U ⊔ Submodule.span K {x} ≤ B.orthogonal (U ⊔ Submodule.span K {x}) := by
      intro a ha
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro b hb
      obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨u', hu', s', hs', rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hs'
      have h1 : B u' u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hUiso hu)) u' hu'
      have h2 : B u' x = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) u' hu'
      have h3 : B x u = 0 := (hB.eq_iff).mp
        ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx) u hu)
      have h4 : B x x = 0 := hB x
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, h3, h4,
        smul_zero, add_zero]
    have hdim : Module.finrank K ↥(U ⊔ Submodule.span K {x}) =
        Nat.findGreatest P (Module.finrank K V) + 1 := by
      have hinf : U ⊓ Submodule.span K {x} = ⊥ :=
        disjoint_iff.mp ((Submodule.disjoint_span_singleton' hx0).mpr hxU)
      have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {x})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0, hUm] at this
      exact this
    have hle := Nat.le_findGreatest (P := P)
      (hdim ▸ Submodule.finrank_le (U ⊔ Submodule.span K {x})) ⟨_, hiso, hdim⟩
    omega
  have heq : B.orthogonal U = U := le_antisymm hmax hUiso
  have hdim := LinearMap.BilinForm.finrank_orthogonal hnd U
  rw [heq] at hdim
  have hle := Submodule.finrank_le U
  exact ⟨Module.finrank K U, by omega⟩

section

open Subgroup
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

theorem eq_of_B_eq (hnd : B.Nondegenerate) {u u' : V} (h : ∀ y, B u y = B u' y) : u = u' := by
  have := hnd.1 (u - u') (fun y => by rw [map_sub, LinearMap.sub_apply, h y, sub_self])
  exact sub_eq_zero.1 this

end

section

/-- A local linear-algebra fact for PF `(11.7)`: a nondegenerate alternating
bilinear form has even finite dimension. -/
theorem even_finrank_of_isAlt_nondegenerate_local
    {K : Type*}
    [Field K]
    [Invertible (2 : K)]
    {V : Type*}
    [AddCommGroup V]
    [Module K V]
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V)
    (hAlt : B.IsAlt)
    (hNondeg : B.Nondegenerate) :
    Even (Module.finrank K V) := by
  by_contra hEven
  have hOdd : Odd (Module.finrank K V) := Nat.not_even_iff_odd.mp hEven
  let b := Module.finBasis K V
  let A := LinearMap.BilinForm.toMatrix b B
  have hA_transpose : A.transpose = -A := by
    ext i j
    simp [A, hAlt.neg_eq (b i) (b j)]
  have hdet_ne_zero : Matrix.det A ≠ 0 :=
    Matrix.Nondegenerate.det_ne_zero
      (LinearMap.BilinForm.Nondegenerate.toMatrix hNondeg b)
  have hdet_eq : Matrix.det A = -Matrix.det A := by
    calc
      Matrix.det A = Matrix.det A.transpose := by rw [Matrix.det_transpose]
      _ = Matrix.det (-A) := by rw [hA_transpose]
      _ = (-1 : K) ^ Fintype.card (Fin (Module.finrank K V)) * Matrix.det A := by
        rw [Matrix.det_neg]
      _ = -Matrix.det A := by
        simp [hOdd.neg_one_pow]
  have htwo_det_zero : (2 : K) * Matrix.det A = 0 := by
    linear_combination hdet_eq
  have htwo_ne_zero : (2 : K) ≠ 0 :=
    Invertible.ne_zero (2 : K)
  exact hdet_ne_zero (mul_eq_zero.mp htwo_det_zero |>.resolve_left htwo_ne_zero)

section

open Matrix
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {b : LinearMap.BilinForm (ZMod 2) V}

end

end

end CFSG
