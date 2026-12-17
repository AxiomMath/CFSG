/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic

/-!
# Linear forms over a separable extension, through the trace

Vendored from Tau Ceti (`TauCeti.RingTheory.Trace.Dual`), which no longer provides this
equivalence. For a finite separable extension `L / K` and an `L`-vector space `V`, composing with
`Tr_{L/K}` identifies the `L`-linear forms on `V` with its `K`-linear forms.

## Main definitions

* `CFSG.ThirdParty.TauCeti.Module.Dual.traceCompEquiv`: the `K`-linear equivalence
  `Module.Dual L V ≃ₗ[K] Module.Dual K V`, `φ ↦ Tr_{L/K} ∘ φ`.
-/

public section

namespace CFSG.ThirdParty.TauCeti.Module.Dual

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [AddCommMonoid V] [Module L V] [Module K V] [IsScalarTower K L V]

/-- The value at `v` of the `L`-linear form attached to a `K`-linear form `μ`: the element of `L`
whose trace pairing is the `K`-linear form `b ↦ μ (b • v)` on `L`. -/
private noncomputable def traceCompInvAux (μ : Module.Dual K V) (v : V) : L :=
  ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).symm
    (μ ∘ₗ (LinearMap.toSpanSingleton L V v).restrictScalars K)

private theorem trace_mul_traceCompInvAux (μ : Module.Dual K V) (v : V) (b : L) :
    Algebra.trace K L (traceCompInvAux (L := L) μ v * b) = μ (b • v) := by
  rw [← Algebra.traceForm_apply, traceCompInvAux, LinearMap.BilinForm.apply_toDual_symm_apply]
  simp

/-- `traceCompInvAux μ v` is the only element of `L` with the trace pairing `b ↦ μ (b • v)`. -/
private theorem eq_traceCompInvAux {μ : Module.Dual K V} {v : V} {x : L}
    (h : ∀ b : L, Algebra.trace K L (x * b) = μ (b • v)) : x = traceCompInvAux μ v :=
  sub_eq_zero.mp <| (traceForm_nondegenerate K L).1 _ fun b ↦ by
    simp [h, trace_mul_traceCompInvAux]

variable (K L V) in
/-- The `L`-linear form attached to a `K`-linear form. -/
private noncomputable def traceCompInvFun (μ : Module.Dual K V) : Module.Dual L V where
  toFun := traceCompInvAux μ
  map_add' v w := (eq_traceCompInvAux fun b ↦ by simp [add_mul, trace_mul_traceCompInvAux]).symm
  map_smul' a v := (eq_traceCompInvAux fun b ↦ by
    simp [mul_comm a, mul_assoc, trace_mul_traceCompInvAux, mul_smul]).symm

private theorem traceCompInvFun_apply (μ : Module.Dual K V) (v : V) :
    traceCompInvFun K L V μ v = traceCompInvAux μ v :=
  (rfl)

variable (K L V) in
/-- **Linear forms over a finite separable extension, through the trace**: composition with
`Tr_{L/K}` identifies the `L`-linear forms on an `L`-vector space with its `K`-linear forms. -/
noncomputable def traceCompEquiv : Module.Dual L V ≃ₗ[K] Module.Dual K V where
  toFun φ := Algebra.trace K L ∘ₗ φ.restrictScalars K
  map_add' φ ψ := by ext; simp
  map_smul' c φ := by ext; simp
  invFun := traceCompInvFun K L V
  left_inv φ := LinearMap.ext fun v ↦ by
    refine (traceCompInvFun_apply _ v).trans (eq_traceCompInvAux fun b ↦ ?_).symm
    simp [mul_comm (φ v) b]
  right_inv μ := LinearMap.ext fun v ↦ by
    simpa [traceCompInvFun_apply] using trace_mul_traceCompInvAux (L := L) μ v 1

/-- The equivalence `traceCompEquiv` composes a linear form with the trace. -/
@[simp]
theorem traceCompEquiv_apply (φ : Module.Dual L V) (v : V) :
    traceCompEquiv K L V φ v = Algebra.trace K L (φ v) :=
  (rfl)

end CFSG.ThirdParty.TauCeti.Module.Dual
