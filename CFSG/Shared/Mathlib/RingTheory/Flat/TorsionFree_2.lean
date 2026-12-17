module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.Quasithin.H13

public theorem card_mulAut_of_sq_eq_one {V : Type} [CommGroup V] [Finite V] (hV : ∀ v : V, v ^ 2 = 1)
    {d : ℕ} (hd : Nat.card V = 2 ^ d) :
    Nat.card (MulAut V) = Nat.card (GL (Fin d) (ZMod 2)) := by
  let _ : Module (ZMod 2) (Additive V) := AddCommGroup.zmodModule (n := 2) fun x => by
    rw [two_nsmul]
    change Additive.ofMul (Additive.toMul x * Additive.toMul x) = 0
    rw [← sq, hV]
    rfl
  have : Module.Finite (ZMod 2) (Additive V) := Module.Finite.of_finite
  have hrank : Module.finrank (ZMod 2) (Additive V) = d := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
    rw [Nat.card_zmod, show Nat.card (Additive V) = Nat.card V from rfl, hd] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  let b := Module.finBasisOfFinrankEq (ZMod 2) (Additive V) hrank
  have e1 : MulAut V ≃ (Additive V ≃+ Additive V) := MulEquiv.toAdditive
  have e2 : (Additive V ≃+ Additive V) ≃ (Additive V ≃ₗ[ZMod 2] Additive V) :=
    { toFun := fun e => e.toLinearEquiv (fun c x => ZMod.map_smul e c x)
      invFun := fun l => l.toAddEquiv
      left_inv := fun e => by ext; rfl
      right_inv := fun l => by ext; rfl }
  rw [Nat.card_congr (e1.trans e2), ← Nat.card_congr
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive V)).toEquiv]
  exact Nat.card_congr (Matrix.GeneralLinearGroup.toLin' b).toEquiv.symm

end CFSG.Quasithin.H13
