module

public import CFSG.LieType.RootSystem.Basic
import CFSG.LieType.RootSystem.Form
import CFSG.Mathlib.Algebra.Module.Submodule.LinearMap

namespace CFSG.StandardType
open CFSG.LieType.RootSystem

public theorem p10_weylAction_pow_eq_one_of_fixes_span {I : Type} [Fintype I] [DecidableEq I]
    {C : Matrix I I ℤ} (hC : TauCeti.IsFiniteType C)
    (t : (coxeterMatrix hC).Group) (ρ σ : I → ℤ) (k : ℕ)
    (hsub : ∀ v : I → ℤ,
      weylAction hC t v - v ∈ Submodule.span ℤ ({ρ, σ} : Set (I → ℤ)))
    (hfixρ : weylAction hC (t ^ k) ρ = ρ)
    (hfixσ : weylAction hC (t ^ k) σ = σ) :
    weylAction hC (t ^ k) = 1 := by
  classical
  set S : Submodule ℤ (I → ℤ) := Submodule.span ℤ ({ρ, σ} : Set (I → ℤ))
  have hmaps : ∀ s ∈ S, weylAction hC t s ∈ S := by
    intro s hs
    have h : weylAction hC t s = s + (weylAction hC t s - s) := by abel
    rw [h]
    exact S.add_mem hs (hsub s)
  have hfix : ∀ s ∈ S, weylAction hC (t ^ k) s = s := by
    intro s hs
    refine Submodule.span_induction (p := fun x _ => weylAction hC (t ^ k) x = x)
      ?_ ?_ ?_ ?_ hs
    · intro x hx
      rcases hx with rfl | rfl
      · exact hfixρ
      · exact hfixσ
    · simp
    · intro x y hx hy ihx ihy
      rw [map_add, ihx, ihy]
    · intro c x hx ih
      rw [map_smul, ih]
  have hmem : ∀ v : I → ℤ, weylAction hC (t ^ k) v - v ∈ S := by
    intro v
    have h := ct_pr_pow_sub_mem_span (weylAction hC t) S hmaps hsub k v
    simpa only [map_pow] using h
  have hinvfix : ∀ s ∈ S, weylAction hC ((t⁻¹) ^ k) s = s := by
    intro s hs
    have h1 : weylAction hC ((t⁻¹) ^ k) (weylAction hC (t ^ k) s) = s := by
      rw [← weylAction_mul_apply, inv_pow, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hfix s hs] at h1
    exact h1
  have hTk_inv_smul : ∀ x : I → ℤ,
      weylAction hC (t ^ k) (weylAction hC ((t⁻¹) ^ k) x) = x := by
    intro x
    rw [← weylAction_mul_apply, inv_pow, mul_inv_cancel, map_one, one_apply_eq_self]
  have horth : ∀ v : I → ℤ, ∀ s ∈ S,
      form hC (toRat (weylAction hC (t ^ k) v - v)) (toRat s) = 0 := by
    intro v s hs
    have h2 : form hC (toRat (weylAction hC (t ^ k) v)) (toRat s) =
        form hC (toRat v) (toRat (weylAction hC ((t⁻¹) ^ k) s)) := by
      have h3 := form_weylAction hC (t ^ k) v (weylAction hC ((t⁻¹) ^ k) s)
      rwa [hTk_inv_smul s] at h3
    have hsplit : form hC (toRat (weylAction hC (t ^ k) v - v)) (toRat s) =
        form hC (toRat (weylAction hC (t ^ k) v)) (toRat s) - form hC (toRat v) (toRat s) := by
      rw [map_sub, map_sub, LinearMap.sub_apply]
    rw [hsplit, h2, hinvfix s hs, sub_self]
  have hfinal : ∀ v : I → ℤ, weylAction hC (t ^ k) v = v := by
    intro v
    have hy : weylAction hC (t ^ k) v - v ∈ S := hmem v
    by_contra hv
    have hne : toRat (weylAction hC (t ^ k) v - v) ≠ 0 := fun h =>
      (sub_ne_zero.mpr hv) (toRat_injective (by simpa using h))
    have hpos := form_pos hC hne
    have hzero := horth v _ hy
    rw [hzero] at hpos
    exact (lt_irrefl (0 : ℚ)) hpos
  apply LinearMap.ext
  intro v
  exact hfinal v

end CFSG.StandardType
