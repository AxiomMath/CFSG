module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace CFSG.Quasithin.E9P2.FinL3
open Matrix

public theorem card_sl3 : Nat.card (SpecialLinearGroup (Fin 3) (ZMod 2)) = 168 := by
  have h := Matrix.card_SL_field (𝔽 := ZMod 2) 3
  rw [ZMod.card] at h
  rw [h]
  norm_num [Fin.prod_univ_succ]

end CFSG.Quasithin.E9P2.FinL3

namespace CFSG

open Matrix in
public theorem card_specialLinearGroup_fin_three_zmod_three : Nat.card (SpecialLinearGroup (Fin 3) (ZMod 3)) = 5616 := by
  rw [Matrix.card_SL_field 3, ZMod.card, Fin.prod_univ_three]
  norm_num

end CFSG

namespace CFSG.HardMathSupport.U4FF

public theorem card_linearEquiv_eq_prod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {n : ℕ} (hn : Module.finrank (ZMod 2) V = n) :
    Nat.card (V ≃ₗ[ZMod 2] V) = ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  let b : Module.Basis (Fin n) (ZMod 2) V := Module.finBasisOfFinrankEq (ZMod 2) V hn
  let e : GL (Fin n) (ZMod 2) ≃* (V ≃ₗ[ZMod 2] V) :=
    (Matrix.GeneralLinearGroup.toLin' b).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V)
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]

end CFSG.HardMathSupport.U4FF

namespace CFSG

public theorem card_gl32 : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

end CFSG

namespace CFSG

public theorem card_GL_two_three : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

end CFSG

namespace CFSG

public theorem card_gl3 : Nat.card (GL (Fin 3) (ZMod 3)) = 11232 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_three, ZMod.card]

end CFSG

namespace CFSG.GF2Type.Smith1980Orth.W4Sigma

public theorem card_linearEquiv_eq_prod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {n : ℕ} (hn : Module.finrank (ZMod 2) V = n) :
    Nat.card (V ≃ₗ[ZMod 2] V) = ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  classical
  let b : Module.Basis (Fin n) (ZMod 2) V := Module.finBasisOfFinrankEq (ZMod 2) V hn
  let e : GL (Fin n) (ZMod 2) ≃* (V ≃ₗ[ZMod 2] V) :=
    (Matrix.GeneralLinearGroup.toLin' b).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V)
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]

end CFSG.GF2Type.Smith1980Orth.W4Sigma

namespace CFSG.GL33

public theorem toArray_getElem! {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.toArray[i]! = l[i] := by
  simp [hi]

end CFSG.GL33
