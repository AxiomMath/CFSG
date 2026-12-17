module

public import CFSG.LocalAnalysis.StandardType.PhanEResSeam
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.ClassicalInvolution.Phan.PhanE.Res

open Matrix CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.RootSystem
  CFSG.LieType.Steinberg CFSG.LieType.Chevalley.CosetBuilding CFSG.Monster.B.Geometry
  CFSG.ClassicalInvolution.Phan.PhanE CFSG.ClassicalInvolution.Phan.PhanE.Flag
  CFSG.LieType.Steinberg.CentralExt.SLClosed CFSG.AGLEmbeddingD2.ParabLevi
open scoped commutatorElement

variable {K : Type} [Group K] {D : UniversalRootDatum K} {n : Fin D.rank → K}
  {H : Fin D.rank → Subgroup K} {Fld : Type} [Field Fld]

set_option hygiene false in
local notation "W" => (coxeterMatrix D.isFiniteType).Group
set_option hygiene false in
local notation "cs" => (coxeterMatrix D.isFiniteType).toCoxeterSystem

section Generation

variable {F : Type} [Field F] {m : ℕ}

end Generation

section Commute

variable {i j : Fin D.rank}

theorem hmbSP_commutes_rankOne_of_cartan (hext : SteinbergExtras D n H) {i j : Fin D.rank}
    (hij : i ≠ j) (hA : D.cartan i j = 0) :
    ∀ x ∈ rankOne D.rootGroup i, ∀ y ∈ rankOne D.rootGroup j, x * y = y * x := by
  have hroot : ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
      ∀ x ∈ D.rootGroup (σ • Pi.single i 1), ∀ y ∈ D.rootGroup (τ • Pi.single j 1),
        x * y = y * x :=
    fun σ τ hσ hτ => hmbSP_commutes_rootGroup_of_cartan_eq_zero hext hij hA hσ hτ
  have h1 : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ x ∈ D.rootGroup (σ • Pi.single i 1), ∀ y ∈ rankOne D.rootGroup j, x * y = y * x :=
    fun σ hσ => hmbSP_commutes_sup_right (by simpa using hroot σ 1 hσ (Or.inl rfl))
      (by simpa using hroot σ (-1) hσ (Or.inr rfl))
  exact comm_sup_left (by simpa using h1 1 (Or.inl rfl))
    (by simpa using h1 (-1) (Or.inr rfl))

end Commute

end CFSG.ClassicalInvolution.Phan.PhanE.Res

end
