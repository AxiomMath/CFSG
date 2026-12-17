module

public import CFSG.LieType.Steinberg.Extras
public import CFSG.LieType.Steinberg.OfCartan
public import CFSG.LieType.Steinberg.Statement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.LieType.Steinberg

open CFSG.LieType.Universal CFSG.LieType.CurtisTits
open scoped commutatorElement

variable {K : Type*} [Group K]

@[expose] def sl2Upper {k : Type*} [Field k] (c : k) : Matrix.SpecialLinearGroup (Fin 2) k :=
  ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩

@[expose] def sl2Lower {k : Type*} [Field k] (c : k) : Matrix.SpecialLinearGroup (Fin 2) k :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

@[expose] def weylElement {k : Type*} [Field k] {r : ℕ} (x : (Fin r → ℤ) → k → K) (i : Fin r)
    (t : kˣ) : K :=
  x (Pi.single i 1) t * x (-Pi.single i 1) (-(t⁻¹ : kˣ)) * x (Pi.single i 1) t

structure ChevalleyExtras (D : UniversalRootDatum K) (k : Type*) [Field k]
    (x : (Fin D.rank → ℤ) → k → K) (C : (Fin D.rank → ℤ) → (Fin D.rank → ℤ) → ℕ × ℕ → ℤ)
    (O : CommOrder (RootSystem.ofCartan D.isFiniteType D.divisible)) : Prop where
  param : IsParametrization (Φ := RootSystem.ofCartan D.isFiniteType D.divisible)
    D.rootGroup x
  comm : CommutatorFormula x O C
  weyl : ∀ i, ∀ β ∈ D.roots, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (t : kˣ) (u : k),
    weylElement x i t * x β u * (weylElement x i t)⁻¹ =
      x (CFSG.LieType.RootSystem.reflection D.cartan i β)
        ((ε : k) * ((t ^ (-(∑ j, D.cartan i j * β j)) : kˣ) : k) * u)
  rankOne : ∀ i, ∃ φ : Matrix.SpecialLinearGroup (Fin 2) k →* K, Function.Injective φ ∧
    (∀ c, φ (sl2Upper c) = x (Pi.single i 1) c) ∧ ∀ c, φ (sl2Lower c) = x (-Pi.single i 1) c
  prodInjective : ∀ (f : (Fin D.rank → ℤ) →+ ℤ) (L : List (Fin D.rank → ℤ)), L.Nodup →
    (∀ γ ∈ L, γ ∈ D.roots ∧ 0 < f γ) → L.Pairwise (fun γ δ => f γ ≤ f δ) →
      ProdInjectiveFor D.rootGroup L
  rankTwo : ∀ i, ∃ δ ∈ D.roots, ∃ γ ∈ D.roots, δ + γ ≠ 0 ∧ ∃ j : ℕ, (j = 1 ∨ j = 2) ∧
    Pi.single i 1 = δ + j • γ ∧ IsUnit (C δ γ (1, j) : k)

end CFSG.LieType.Steinberg

end

namespace CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2
open CFSG.LieType.Steinberg
open Matrix
variable {k : Type*} [Field k]

public theorem sl2L_coe (c : k) :
    ((sl2Lower c : Matrix.SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      !![1, 0; c, 1] := rfl

end CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2

namespace CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2
open CFSG.LieType.Steinberg
open Matrix
variable {k : Type*} [Field k]

public theorem sl2U_coe (c : k) :
    ((sl2Upper c : Matrix.SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      !![1, c; 0, 1] := rfl

end CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2

namespace CFSG.ClassicalInvolution.WeakCT
open CFSG.LieType
open scoped commutatorElement MatrixGroups
variable {F : Type} [Field F]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.LieComp.TriA2.coe_sl2Upper' (c : F) :
    ((Steinberg.sl2Upper c : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![1, c; 0, 1] := rfl

end CFSG.ClassicalInvolution.WeakCT

namespace CFSG.RankThree.PartOne.SEITZ3
open CFSG.LieType.Steinberg
variable {F : Type*} [Field F]

public theorem _root_.CFSG.ABGTheoremB.sl2Lower_zero' : sl2Lower (0 : F) = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower]

end CFSG.RankThree.PartOne.SEITZ3

namespace CFSG.RankThree.PartOne.SEITZ3
open CFSG.LieType.Steinberg
variable {F : Type*} [Field F]

public theorem _root_.CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2.sl2Upper_zero' : sl2Upper (0 : F) = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper]

end CFSG.RankThree.PartOne.SEITZ3

namespace CFSG.Timmesfeld.ARS.CaseH.Coords
open scoped commutatorElement
open Matrix
open CFSG.LieType.Steinberg
variable {F : Type} {E : Type} [Field F] [Field E] [CharP E 2] [CharP F 2]

end CFSG.Timmesfeld.ARS.CaseH.Coords

namespace CFSG.Timmesfeld.ARS.CaseH.Coords
open scoped commutatorElement
open Matrix
open CFSG.LieType.Steinberg
variable {F : Type} {E : Type} [Field F] [Field E] [CharP E 2] [CharP F 2]

end CFSG.Timmesfeld.ARS.CaseH.Coords

namespace CFSG.ClassicalInvolution.WeakCT
open CFSG.LieType
open scoped commutatorElement MatrixGroups
variable {F : Type} [Field F]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.LieComp.TriA2.coe_sl2Lower' (c : F) :
    ((Steinberg.sl2Lower c : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; c, 1] := rfl

end CFSG.ClassicalInvolution.WeakCT

namespace CFSG.ClassicalInvolution.Phan.PhanE
open scoped MatrixGroups
variable {Fld : Type} [Field Fld]

public theorem q2nPE_weylMat :
    ((CFSG.LieType.Steinberg.sl2Upper 1 * CFSG.LieType.Steinberg.sl2Lower (-1) *
      CFSG.LieType.Steinberg.sl2Upper 1 : SL(2, Fld)) : Matrix (Fin 2) (Fin 2) Fld) =
      !![0, 1; -1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CFSG.LieType.Steinberg.sl2Upper, CFSG.LieType.Steinberg.sl2Lower,
      Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2
open CFSG.LieType.Steinberg
open Matrix
variable {k : Type*} [Field k]

public theorem sl2Lower_inv' (a : k) : (sl2Lower a)⁻¹ = sl2Lower (-a) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  simp only [Matrix.SpecialLinearGroup.coe_mul, sl2L_coe, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2

namespace CFSG.ComponentClassification.RankTwoClassical
open Matrix
open CFSG.LieType.Steinberg (sl2Upper sl2Lower)
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem sl2Upper_injective : Function.Injective (sl2Upper : K → SL(2, K)) := fun a b h => by
  have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simpa [sl2Upper] using this

end CFSG.ComponentClassification.RankTwoClassical
