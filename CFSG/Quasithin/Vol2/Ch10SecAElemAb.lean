module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_4

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecA

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] noncomputable def mulAutPiEquivLinearEquiv (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 2)) ≃*
      ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) where
  toFun φ :=
    { ((AddEquiv.toMultiplicative.symm φ :
          (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).toAddMonoidHom.toZModLinearMap 2) with
      invFun := (AddEquiv.toMultiplicative.symm φ : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).symm
      left_inv :=
        (AddEquiv.toMultiplicative.symm φ : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).left_inv
      right_inv :=
        (AddEquiv.toMultiplicative.symm φ : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).right_inv }
  invFun ψ := AddEquiv.toMultiplicative ψ.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[expose] noncomputable def mulAutPiEquivGL (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 2)) ≃* GL (Fin d) (ZMod 2) :=
  (mulAutPiEquivLinearEquiv d).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin d → ZMod 2)).symm.trans
      (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod 2)).symm)

theorem card_mulAut_of_sq_eq_one {W : Type*} [CommGroup W] [Finite W]
    (h2 : ∀ w : W, w ^ 2 = 1) {d : ℕ} (hcard : Nat.card W = 2 ^ d) :
    Nat.card (MulAut W) = Nat.card (GL (Fin d) (ZMod 2)) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_vec h2 hcard
  exact Nat.card_congr ((MulAut.congr e).trans (mulAutPiEquivGL d)).toEquiv

end CFSG.Quasithin.Vol2.Ch10.SecA

end

namespace CFSG.ASVolI.ChIJK.RuType.BridgeOne

public theorem mulAutPiEquivGL_symm_apply (d : ℕ) (γ : GL (Fin d) (ZMod 2))
    (x : Multiplicative (Fin d → ZMod 2)) :
    (CFSG.Quasithin.Vol2.Ch10.SecA.mulAutPiEquivGL d).symm γ x =
      Multiplicative.ofAdd ((γ : Matrix (Fin d) (Fin d) (ZMod 2)).mulVec
        (Multiplicative.toAdd x)) := by
  simp [CFSG.Quasithin.Vol2.Ch10.SecA.mulAutPiEquivGL,
    CFSG.Quasithin.Vol2.Ch10.SecA.mulAutPiEquivLinearEquiv,
    LinearMap.GeneralLinearGroup.generalLinearEquiv]

end CFSG.ASVolI.ChIJK.RuType.BridgeOne

namespace CFSG.ASVolI.ChIJK.RuType.BridgeOne

public theorem mulAutPiEquivGL_mulVec (d : ℕ) (φ : MulAut (Multiplicative (Fin d → ZMod 2)))
    (v : Fin d → ZMod 2) :
    ((CFSG.Quasithin.Vol2.Ch10.SecA.mulAutPiEquivGL d φ : GL (Fin d) (ZMod 2)) :
      Matrix (Fin d) (Fin d) (ZMod 2)).mulVec v =
        Multiplicative.toAdd (φ (Multiplicative.ofAdd v)) := by
  have h := mulAutPiEquivGL_symm_apply d (CFSG.Quasithin.Vol2.Ch10.SecA.mulAutPiEquivGL d φ)
    (Multiplicative.ofAdd v)
  rw [MulEquiv.symm_apply_apply] at h
  rw [h]
  rfl

end CFSG.ASVolI.ChIJK.RuType.BridgeOne
