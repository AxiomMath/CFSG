module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}

public lemma map_add_eq (f e : V) : Q (f + e) = Q f + Q e + polar Q f e := by
  rw [polar]; ring

end CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

namespace CFSG.GF2Type.Widths1112
open LinearMap
open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem exists_polar_eq_one {q : QuadraticForm (ZMod 2) V}
    (hnd : (QuadraticMap.polarBilin q).Nondegenerate) {v : V} (hv : v ≠ 0) :
    ∃ y, polar q v y = 1 := by
  by_contra hcon
  have key : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  apply hv
  apply hnd.1 v
  intro y
  rw [QuadraticMap.polarBilin_apply_apply]
  exact key _ (fun h => hcon ⟨y, h⟩)

end CFSG.GF2Type.Widths1112

namespace CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem polarBilin_isRefl : (polarBilin Q).IsRefl := fun x y h => by
  rw [polarBilin_apply_apply] at h ⊢
  rwa [polar_comm]

end CFSG.ClassicalGroups.Orthogonal
