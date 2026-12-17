module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.BenderSuzuki

/-- The automorphism group of an elementary abelian group of order eight has
order `168`. -/
public theorem ii1Hering31_mulAut_card_eq_168
    {N : Type*} [Group N] [Finite N]
    [IsElementaryAbelian 2 N]
    (hcard : Nat.card N = 8) :
    Nat.card (MulAut N) = 168 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative N :=
    (inferInstance : IsElementaryAbelian 2 N).toIsMulCommutative
  let : CommGroup N := IsMulCommutative.instCommGroup
  let Q := Additive N
  let : AddCommGroup Q := Additive.addCommGroup
  let : Module (ZMod 2) Q := inferInstance
  let : Finite Q := inferInstance
  let : Module.Finite (ZMod 2) Q := Module.Finite.of_finite
  let eAdd : MulAut N ≃* Multiplicative (AddAut Q) :=
    (AddAutAdditive N).toMultiplicative.symm
  let eAddLin : Multiplicative (AddAut Q) ≃* (Q ≃ₗ[ZMod 2] Q) :=
    { toFun := fun a =>
        (a : AddAut Q).toLinearEquiv (fun c x => by
          change (a : AddAut Q) (c • x) = c • (a : AddAut Q) x
          exact ZMod.map_smul (a : AddAut Q).toAddMonoidHom c x)
      invFun := fun a => Multiplicative.ofAdd a.toAddEquiv
      left_inv := by
        intro a
        apply Multiplicative.toAdd.injective
        ext x
        rfl
      right_inv := by
        intro a
        ext x
        rfl
      map_mul' := by
        intro a b
        ext x
        rfl }
  let eLin : Multiplicative (AddAut Q) ≃*
      LinearMap.GeneralLinearGroup (ZMod 2) Q :=
    eAddLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) Q).symm
  let n := Module.finrank (ZMod 2) Q
  let basis : Module.Basis (Fin n) (ZMod 2) Q :=
    Module.finBasis (ZMod 2) Q
  let eMatrix : MulAut N ≃* GL (Fin n) (ZMod 2) :=
    (eAdd.trans eLin).trans (Matrix.GeneralLinearGroup.toLin' basis).symm
  have hcardQ : Nat.card Q = 2 ^ n := by
    simpa [Q, n, ZMod.card] using
      (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Q))
  have hn : n = 3 := by
    have hpow : 2 ^ n = 8 := hcardQ.symm.trans (by
      simpa [Q] using
        (Nat.card_congr (Additive.ofMul (α := N))).symm.trans hcard)
    apply Nat.pow_right_injective (by norm_num : 2 ≤ 2)
    norm_num [Nat.choose]
    exact hpow
  rw [Nat.card_congr eMatrix.toEquiv, hn, Matrix.card_GL_field]
  norm_num [Fin.prod_univ_succ]

end CFSG.BenderSuzuki
