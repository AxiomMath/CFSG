module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Alternating.DomCoprod`

Lemmas about notions from `Mathlib.LinearAlgebra.Alternating.DomCoprod` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma hdRo7DCardAux_ext {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {m : ℕ} {b : Module.Basis (Fin m) (ZMod p) V} {a₁ a₂ : V ≃ₗ[ZMod p] V}
    (h : ∀ i, a₁ (b i) = a₂ (b i)) : a₁ = a₂ := by
  have hlin : (a₁ : V →ₗ[ZMod p] V) = (a₂ : V →ₗ[ZMod p] V) := b.ext h
  exact LinearEquiv.ext (fun v => congrArg (fun f : V →ₗ[ZMod p] V => f v) hlin)

theorem hdRo7SUNormAux_coord_equiv {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) V) (σ : Equiv.Perm (Fin m)) (w : V) (j : Fin m) :
    b.coord j ((b.equiv b σ) w) = b.coord (σ.symm j) w := by
  have h : (b.coord j).comp ((b.equiv b σ).toLinearMap) = b.coord (σ.symm j) := by
    refine b.ext (fun i => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    by_cases hij : σ i = j
    · have hji : i = σ.symm j := by rw [← hij, Equiv.symm_apply_apply]
      simp [hji]
    · have hji : i ≠ σ.symm j := by
        intro h'
        exact hij (by rw [h', Equiv.apply_symm_apply])
      simp [hij, hji]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    congrArg (fun φ : V →ₗ[ZMod p] (ZMod p) => φ w) h

end CFSG
