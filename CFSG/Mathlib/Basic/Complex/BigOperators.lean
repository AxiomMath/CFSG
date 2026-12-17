module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Supplementary lemmas for `Mathlib.Basic.Complex.BigOperators`

Lemmas about notions from `Mathlib.Basic.Complex.BigOperators` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_hom_units_apply_ne_one {T : Type*} [Group T] [Finite T]
    (hcomm : ∀ a b : T, a * b = b * a) {g : T} (hg : g ≠ 1) : ∃ θ : T →* ℂˣ, θ g ≠ 1 := by
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := hcomm }
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := Additive T)
    (a := Additive.ofMul g)).mpr (by simpa using hg)
  refine ⟨(ψ.toMonoidHom).toHomUnits, ?_⟩
  intro h
  apply hψ
  have h1 := congrArg Units.val h
  exact h1

open scoped Classical in
theorem finsum_mem_eq_sum_ite {α : Type*} [Fintype α] (S : Set α) (F : α → ℂ) :
    ∑ᶠ b ∈ S, F b = ∑ b : α, if b ∈ S then F b else 0 := by
  classical
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun b _ => Set.indicator_apply S F b

theorem normSq_three_cells_le_sum_pf39
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I → J → ℂ) (p q r : I × J)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Complex.normSq (a p.1 p.2) + Complex.normSq (a q.1 q.2) +
      Complex.normSq (a r.1 r.2) ≤
        ∑ x : I × J, Complex.normSq (a x.1 x.2) := by
  classical
  let s : Finset (I × J) := {p, q, r}
  have hs_sub : s ⊆ Finset.univ := by
    intro x _hx
    simp
  have hsum_s :
      Finset.sum s (fun x => Complex.normSq (a x.1 x.2)) =
        Complex.normSq (a p.1 p.2) + Complex.normSq (a q.1 q.2) +
          Complex.normSq (a r.1 r.2) := by
    simp [s, hpq, hpr, hqr, add_comm, add_left_comm]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hs_sub
    (by intro x _hxuniv _hxs; exact Complex.normSq_nonneg (a x.1 x.2))
  rw [← hsum_s]
  exact hle

end CFSG
