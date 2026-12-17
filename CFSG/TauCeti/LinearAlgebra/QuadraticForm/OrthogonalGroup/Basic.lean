module

public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import Init.Core

/-!
# Supplementary lemmas for `TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic`

Lemmas about notions from `TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem mem_commutator_of_coe_mem {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {g : ↥(TauCeti.QuadraticMap.orthogonalGroup Q)}
    (hg : (g : V ≃ₗ[K] V) ∈ ⁅TauCeti.QuadraticMap.orthogonalGroup Q,
      TauCeti.QuadraticMap.orthogonalGroup Q⁆) :
    g ∈ commutator ↥(TauCeti.QuadraticMap.orthogonalGroup Q) := by
  rw [← Subgroup.map_subtype_commutator] at hg
  obtain ⟨g', hg', hgg'⟩ := hg
  rwa [← Subtype.ext hgg']

section

open Module QuadraticMap
variable {K : Type} {V : Type} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Finite K] [FiniteDimensional K V] in
theorem apply_eq_of_polar_sq_eq {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {g : V ≃ₗ[K] V} {u : V}
    (hu : ∀ x : V, (polar Q x u) ^ 2 = Q (g x - x)) {h : V ≃ₗ[K] V}
    (hh : h ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (hhg : h * g = g * h) : h u = u := by
  have key : ∀ y : V, polar Q (h y) u = polar Q y u := by
    intro y
    apply CharTwo.sq_inj.mp
    rw [hu (h y), hu y]
    have hcomm : g (h y) = h (g y) := by
      have h1 := congrArg (fun e : V ≃ₗ[K] V => e y) hhg
      simpa [mul_apply_eq_comp] using h1.symm
    have h2 : h (g y) - h y = h (g y - y) := by rw [map_sub]
    rw [hcomm, h2, TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hh]
  have key2 : ∀ x : V, polar Q x (h u) = polar Q x u := by
    intro x
    calc polar Q x (h u)
        = polar Q (h (h.symm x)) (h u) := by rw [LinearEquiv.apply_symm_apply h x]
      _ = polar Q (h.symm x) u :=
          TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup hh _ _
      _ = polar Q (h (h.symm x)) u := (key (h.symm x)).symm
      _ = polar Q x u := by rw [LinearEquiv.apply_symm_apply h x]
  have hzero : h u - u = 0 := by
    refine hQ.1 _ fun x => ?_
    rw [polarBilin_apply_apply, QuadraticMap.polar_sub_left, polar_comm Q (h u) x,
      polar_comm Q u x, key2, sub_self]
  exact sub_eq_zero.mp hzero

end

section

open Subgroup
variable {K : Type} [Field K] [Finite K] {d : ℕ}

theorem omega_finite_orthogonalGroup (Q : QuadraticForm K (Fin d → K)) :
    Finite (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  Finite.of_injective (fun g : TauCeti.QuadraticMap.orthogonalGroup Q =>
    ((g.val : (Fin d → K) ≃ₗ[K] (Fin d → K)) : (Fin d → K) → (Fin d → K)))
    (fun _a _b h => Subtype.ext (LinearEquiv.coe_injective h))

end

section

lemma fepome_polar_of_mem_orthogonalGroup {F V : Type} [Field F] [AddCommGroup V]
    [Module F V] (Q : QuadraticForm F V) {gV : V ≃ₗ[F] V}
    (horth : gV ∈ TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∀ u w : V, QuadraticMap.polar Q (gV u) (gV w) = QuadraticMap.polar Q u w := by
  intro u w
  have h2 : Q (gV (u + w)) = Q (u + w) :=
    (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp horth) (u + w)
  have hE1 : Q (gV u) + Q (gV w) + QuadraticMap.polar Q (gV u) (gV w) =
      Q (gV (u + w)) := by
    rw [map_add, QuadraticMap.map_add Q]
  have hE2 : Q u + Q w + QuadraticMap.polar Q u w = Q (u + w) :=
    (QuadraticMap.map_add Q u w).symm
  have hE : Q (gV u) + Q (gV w) + QuadraticMap.polar Q (gV u) (gV w) =
      Q u + Q w + QuadraticMap.polar Q u w := hE1.trans (h2.trans hE2.symm)
  rw [(TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp horth) u,
    (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp horth) w] at hE
  exact add_left_cancel (show (Q u + Q w) + QuadraticMap.polar Q (gV u) (gV w) =
    (Q u + Q w) + QuadraticMap.polar Q u w from hE)

theorem orthMinus_map_autCongr_orthogonalGroup {K : Type*} [Field K] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (e : Q₁.IsometryEquiv Q₂) :
    (TauCeti.QuadraticMap.orthogonalGroup Q₁).map
        (LinearEquiv.autCongr e.toLinearEquiv).toMonoidHom =
      TauCeti.QuadraticMap.orthogonalGroup Q₂ := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine TauCeti.QuadraticMap.mem_orthogonalGroup_iff.2 fun m => ?_
    rw [MulEquiv.coe_toMonoidHom, LinearEquiv.autCongr_apply_apply]
    erw [e.map_app, TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hf, ← e.map_app,
      e.apply_symm_apply]
  · intro hg
    refine ⟨(LinearEquiv.autCongr e.toLinearEquiv).symm g,
      TauCeti.QuadraticMap.mem_orthogonalGroup_iff.2 fun m => ?_, MulEquiv.apply_symm_apply _ _⟩
    rw [LinearEquiv.autCongr_symm_apply_apply]
    erw [← e.map_app, e.apply_symm_apply, TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hg,
      e.map_app]

end

end CFSG
