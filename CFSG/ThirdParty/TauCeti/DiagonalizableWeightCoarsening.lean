/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# Pushing characters forward collects weight submodules

This file is adapted from the TauCeti repository, commit
`3c85a89bedd31a6470cac38648f51cc8310b173d` (both theorems are unchanged at `main` commit
`4fdaa79110c23d1418f87f2b4236a93074040a84`), released under the Apache 2.0 license:
`TauCeti.DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp` of
`TauCeti/Algebra/AlgebraicGroup/DiagonalizableGroup/Weight.lean` and
`Derivation.adjointWeightSpace_mapDomainBialgHom_comp` of
`TauCeti/Algebra/AlgebraicGroup/Tangent/RootSpace.lean`. The CFSG dependency pin
`6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380` has neither. The statements are unchanged; the
declarations are placed in the namespace `CFSG.ThirdParty.TauCeti`, so that a later TauCeti bump
does not clash with the upstream names.

For `q : X →* Y`, the `y`-weight submodule of a comodule corestricted along `R[q] ∘ π` is the sum
of the `x`-weight submodules for `π` over the characters `x` with `q x = y`. For commutative
groups this is the restriction of a representation along `D(Y) → D(X) → G`. Applied to the
adjoint comodule, the `n`-weight space of `Lie G` for `D(N) → D(M) → G` is the sum of the
`m`-weight spaces for `D(M) → G` over `q m = n`.

## Adaptations to the pinned API

Upstream reads `DiagonalizableGroup.weightSpace` and `Derivation.adjointWeightSpace`
definitionally, which works inside the files defining them. Here neither definition is unfolded:
membership is converted through `TauCeti.DiagonalizableGroup.mem_weightSpace`,
`TauCeti.Comodule.mem_weightSpace`, `TauCeti.Comodule.corestrict_coact_apply` and
`Derivation.mem_adjointWeightSpace`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c (diagonalizable groups and their
  representations).
-/

public section

open scoped TensorProduct

namespace CFSG.ThirdParty.TauCeti

open _root_.TauCeti

namespace DiagonalizableGroup

variable {R : Type*} [CommSemiring R]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- Membership in a diagonalizable weight submodule is membership in the weight submodule of the
corestricted comodule. -/
private theorem mem_weightSpace_iff_corestrict (π : C →ₗc[R] MonoidAlgebra R X) (x : X) (v : V) :
    v ∈ _root_.TauCeti.DiagonalizableGroup.weightSpace V π x ↔
      v ∈ (letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
        Comodule.weightSpace R X V x) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  rw [_root_.TauCeti.DiagonalizableGroup.mem_weightSpace, Comodule.mem_weightSpace,
    Comodule.corestrict_coact_apply]

end DiagonalizableGroup

namespace Derivation

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {M : Type w} [CommGroup M]

/-- The adjoint weight submodule is the diagonalizable weight submodule of the adjoint
comodule. -/
private theorem adjointWeightSpace_eq_weightSpace (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    letI : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
      _root_.Derivation.adjointComodule (R := R) (H := H)
    _root_.Derivation.adjointWeightSpace π α =
      _root_.TauCeti.DiagonalizableGroup.weightSpace (Module.Dual R (Bialgebra.CotangentSpace R H))
        π.toCoalgHom α := by
  let : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    _root_.Derivation.adjointComodule (R := R) (H := H)
  ext x
  rw [_root_.Derivation.mem_adjointWeightSpace, _root_.TauCeti.DiagonalizableGroup.mem_weightSpace]

end Derivation

end CFSG.ThirdParty.TauCeti
