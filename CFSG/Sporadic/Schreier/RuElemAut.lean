module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Field.ZMod

public noncomputable section

namespace CFSG.Sporadic.RuSchreier

open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

@[expose] def ruAddAutEquivLinear (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    Multiplicative (AddAut V) ≃* (V ≃ₗ[ZMod p] V) where
  toFun a := (Multiplicative.toAdd a).toLinearEquiv fun c x =>
    ZMod.map_smul (Multiplicative.toAdd a) c x
  invFun f := Multiplicative.ofAdd f.toAddEquiv
  left_inv _ := rfl
  right_inv f := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[expose] def ruMulAutEquivGL (n : ℕ) :
    MulAut (Multiplicative (Fin n → ZMod p)) ≃* GL (Fin n) (ZMod p) :=
  ((MulAutMultiplicative (Fin n → ZMod p)).trans
    (ruAddAutEquivLinear (p := p) (Fin n → ZMod p))).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin n → ZMod p)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm)

variable {W : Type*} [Group W]

theorem ru_card_mulAut_elementary [Finite W] (hcomm : ∀ a b : W, a * b = b * a)
    (hpow : ∀ a : W, a ^ p = 1) {n : ℕ} (hcard : Nat.card W = p ^ n) :
    Nat.card (MulAut W) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_of_elementary hcomm hpow hcard
  rw [Nat.card_congr ((MulAut.congr e).trans (ruMulAutEquivGL n)).toEquiv, Matrix.card_GL_field,
    ZMod.card]

theorem ru_card_mulAut_eight [Finite W] (hcomm : ∀ a b : W, a * b = b * a)
    (hpow : ∀ a : W, a ^ 2 = 1) (hcard : Nat.card W = 8) : Nat.card (MulAut W) = 168 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [ru_card_mulAut_elementary hcomm hpow (n := 3) (by rw [hcard]; norm_num)]
  simp [Fin.prod_univ_succ]

end CFSG.Sporadic.RuSchreier
