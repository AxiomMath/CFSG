module

public import CFSG.LieType.Steinberg.Adjoint.Ops
import CFSG.Mathlib.Data.List.Basic

@[expose] public section

public noncomputable section

namespace CFSG.LieType.Steinberg.Adjoint

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley.RootWalk

variable {τ : Tag}

namespace AVec

variable (τ) (R : Type*) [CommRing R]

variable {τ R}

@[simp] theorem interp_zero_without117 : interp τ R zero = 0 := rfl

@[simp] theorem interp_root_without117 (m : ℕ) (c : ℤ) :
    interp τ R (root m c) = (c : R) • rootVec τ R (τ.rootCertificate.root m) := rfl

@[simp] theorem interp_hvec_without117 (v : List ℤ) :
    interp τ R (hvec v) = ∑ j : Fin τ.rank, (v.getD j 0 : R) • hVec τ R j := rfl

end AVec

open AVec

namespace AdjData

variable (D : AdjData τ) (R : Type*) [CommRing R]

variable {R}

end AdjData
end CFSG.LieType.Steinberg.Adjoint

end
