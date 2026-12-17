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
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

public noncomputable section

namespace CFSG.GH74.GLS.Stage4.Hex

abbrev SL2 (F : Type*) [Field F] : Type _ := Matrix.SpecialLinearGroup (Fin 2) F

section Elements

variable {F : Type*} [Field F]

@[expose] def sl2U (c : F) : SL2 F := ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩

@[expose] def sl2L (c : F) : SL2 F := ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

@[expose] def sl2D (t : Fˣ) : SL2 F :=
  ⟨!![(t : F), 0; 0, ((t⁻¹ : Fˣ) : F)], by simp [Matrix.det_fin_two]⟩

variable (F) in
@[expose] def sl2W : SL2 F := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] theorem coe_sl2U (c : F) : (sl2U c : Matrix (Fin 2) (Fin 2) F) = !![1, c; 0, 1] := rfl

@[simp] theorem coe_sl2L (c : F) : (sl2L c : Matrix (Fin 2) (Fin 2) F) = !![1, 0; c, 1] := rfl

@[simp] theorem coe_sl2D (t : Fˣ) :
    (sl2D t : Matrix (Fin 2) (Fin 2) F) = !![(t : F), 0; 0, ((t⁻¹ : Fˣ) : F)] := rfl

@[simp] theorem coe_sl2W : (sl2W F : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0] := rfl

theorem sl2_ext {A B : SL2 F} (h : (A : Matrix (Fin 2) (Fin 2) F) = B) : A = B :=
  Subtype.ext h

theorem sl2U_add (c d : F) : sl2U (c + d) = sl2U c * sl2U d := by
  apply sl2_ext
  simp [Matrix.SpecialLinearGroup.coe_mul, add_comm]

theorem sl2L_add (c d : F) : sl2L (c + d) = sl2L c * sl2L d := by
  apply sl2_ext
  simp [Matrix.SpecialLinearGroup.coe_mul]

theorem sl2U_zero : sl2U (0 : F) = 1 := by
  apply sl2_ext
  simp [Matrix.one_fin_two]

theorem sl2L_zero : sl2L (0 : F) = 1 := by
  apply sl2_ext
  simp [Matrix.one_fin_two]

theorem sl2U_injective : Function.Injective (sl2U : F → SL2 F) := by
  intro c d h
  have := congrArg (fun x : SL2 F => (x : Matrix (Fin 2) (Fin 2) F) 0 1) h
  simpa using this

theorem sl2L_injective : Function.Injective (sl2L : F → SL2 F) := by
  intro c d h
  have := congrArg (fun x : SL2 F => (x : Matrix (Fin 2) (Fin 2) F) 1 0) h
  simpa using this

end Elements

@[expose] def SL2At {G : Type} [Group G] (H N : Subgroup G) (root : ℤ → Subgroup G) (i : ℤ) :
    Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = Nat.card (root i) ∧
    ∃ φ : SL2 F →* G, Function.Injective φ ∧ (∀ x, x ∈ root i ↔ ∃ c, φ (sl2U c) = x) ∧
      (∀ x, x ∈ root (-i) ↔ ∃ c, φ (sl2L c) = x) ∧ (∀ t : Fˣ, φ (sl2D t) ∈ H) ∧ φ (sl2W F) ∈ N

end CFSG.GH74.GLS.Stage4.Hex

end

namespace CFSG.GH74.GLS.Stage4.SL2
open Matrix
open CFSG.GH74.GLS.Stage4.Hex
open scoped MatrixGroups Pointwise
variable {F : Type} [Field F]

public theorem sl2U_inv (t : F) : (sl2U t)⁻¹ = sl2U (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← sl2U_add, add_neg_cancel, sl2U_zero]

end CFSG.GH74.GLS.Stage4.SL2

namespace CFSG.GH74.GLS.Stage4.Rest.T6
open Subgroup
open CFSG.GH74.GLS.Stage4.Hex
variable {G : Type} [Group G] {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem t6_map_comap {φ : SL2 F →* G} {Y : Subgroup G} (h : Y ≤ φ.range) : (Y.comap φ).map φ = Y :=
  Subgroup.map_comap_eq_self h

end CFSG.GH74.GLS.Stage4.Rest.T6

namespace CFSG.GH74.GLS.Stage4.Hex
variable {F : Type*} [Field F]

public theorem sl2D_mul_sl2U (t : Fˣ) (c : F) : sl2D t * sl2U c = sl2U ((t : F) ^ 2 * c) * sl2D t := by
  apply sl2_ext
  have ht : (t : F) ≠ 0 := t.ne_zero
  simp [Matrix.SpecialLinearGroup.coe_mul]
  field_simp

end CFSG.GH74.GLS.Stage4.Hex

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.GH74.GLS.Stage4.Hex
variable {F : Type} [Field F]

public theorem g4l2_sl2W_pow_four : sl2W F ^ 4 = 1 := by
  apply sl2_ext
  simp [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.one_fin_two]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.GH74.GLS.SP.Local
open CFSG.GH74.GLS.Stage4.Hex
variable {F : Type} [Field F]

public theorem sl2D_inv' (t : Fˣ) : (sl2D t)⁻¹ = sl2D t⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.GH74.GLS.SP.Local

namespace CFSG.GH74.GLS.Stage4.Rest.T2
open CFSG.GH74.GLS.Stage4.Hex
variable {F : Type} [Field F]

public theorem t2A_det (x : SL2 F) :
    (x : Matrix (Fin 2) (Fin 2) F) 0 0 * (x : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (x : Matrix (Fin 2) (Fin 2) F) 0 1 * (x : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
  have h := x.2
  rwa [Matrix.det_fin_two] at h

end CFSG.GH74.GLS.Stage4.Rest.T2

namespace CFSG.GH74.GLS.SP.Local
open CFSG.GH74.GLS.Stage4.Hex
variable {F : Type} [Field F]

public theorem sl2W_eq_prod : sl2W F = sl2U 1 * sl2L (-1) * sl2U 1 := by
  apply sl2_ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.GH74.GLS.SP.Local

namespace CFSG.GH74.GLS.SP.Local
open CFSG.GH74.GLS.Stage4.Hex
variable {F : Type} [Field F]

public theorem sl2D_conj_sl2U (t : Fˣ) (s : F) : sl2D t * sl2U s * (sl2D t)⁻¹ = sl2U ((t : F) ^ 2 * s) := by
  rw [mul_inv_eq_iff_eq_mul, Stage4.Hex.sl2D_mul_sl2U]

end CFSG.GH74.GLS.SP.Local
