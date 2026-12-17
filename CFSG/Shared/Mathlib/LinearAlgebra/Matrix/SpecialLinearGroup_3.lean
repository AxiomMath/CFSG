module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.ShultStronglyClosedTI
open Matrix
open scoped MatrixGroups
universe u
variable {K : Type u} [Field K]

public theorem linearCover_sl_center_eq_bot [CharP K 2] :
    Subgroup.center (SpecialLinearGroup (Fin 2) K) = ⊥ := by
  apply le_antisymm _ bot_le
  intro A hA
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr1 : r = 1 := CharTwo.sq_inj.mp (by simpa using hr)
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  change A.val = (1 : Matrix (Fin 2) (Fin 2) K)
  simpa [hr1, Matrix.scalar] using hscalar.symm

end CFSG.ShultStronglyClosedTI

namespace CFSG

open Subgroup in
public theorem center_SL_zmod_two : center (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin] at hr
  have key : ∀ r : ZMod 2, r ^ 4 = 1 → r = 1 := by decide
  have hr1 : r = 1 := key r hr
  rw [hr1] at hrA
  refine mem_bot.2 (Subtype.ext ?_)
  rw [← hrA]
  simp

end CFSG

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab
open Matrix
open MatrixGroups
variable {F : Type} [Field F]

public theorem eq_one_or_neg_one_of_mem_center {B : SL(2, F)} (hB : B ∈ Subgroup.center SL(2, F)) :
    B = 1 ∨ B = -1 := by
  obtain ⟨r, hr, hrB⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hB
  have hr2 : r * r = 1 := by simpa [sq] using hr
  rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
  · left
    apply Subtype.ext
    rw [← hrB]; simp
  · right
    apply Subtype.ext
    rw [← hrB, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.scalar_apply]
    ext i j
    by_cases hij : i = j <;> simp [hij]

end CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab

namespace CFSG.Quasithin.B412
open Matrix
variable {n : ℕ}

public theorem mulVec_ne_zero (s : SpecialLinearGroup (Fin n) (ZMod 2)) {v : Fin n → ZMod 2}
    (hv : v ≠ 0) : (s : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have e : ((s⁻¹ : SpecialLinearGroup (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *
      (s : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
    have e1 := congrArg (fun g : SpecialLinearGroup (Fin n) (ZMod 2) =>
      (g : Matrix (Fin n) (Fin n) (ZMod 2))) (inv_mul_cancel s)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using e1
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, h, mulVec_zero]

end CFSG.Quasithin.B412
