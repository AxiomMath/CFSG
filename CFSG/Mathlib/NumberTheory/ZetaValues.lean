module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.ZetaValues`

Lemmas about notions from `Mathlib.NumberTheory.ZetaValues` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_image_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) : (Finset.univ.image A.mulVec).card = 2 ^ A.rank := by
  have h1 : (Finset.univ.image A.mulVec).card = Nat.card (Set.range A.mulVec) := by
    rw [Nat.card_eq_card_toFinset, Set.toFinset_range]
  have h2 : Set.range A.mulVec = (LinearMap.range A.mulVecLin : Set (ι → ZMod 2)) := by
    rw [LinearMap.coe_range, Matrix.coe_mulVecLin]
  have hfin : Module.Finite (ZMod 2) (LinearMap.range A.mulVecLin) := Module.Finite.range _
  have h3 := @Module.natCard_eq_pow_finrank (ZMod 2) (LinearMap.range A.mulVecLin) _
    (Submodule.addCommGroup _) (Submodule.module _) hfin
  rw [h1, h2, SetLike.coe_sort_coe, h3, Nat.card_zmod, Matrix.finrank_range_mulVecLin]

theorem rank_conj_sub_one {m : ℕ} {A P B : Matrix (Fin m) (Fin m) (ZMod 2)} (hAB : A * B = 1) :
    (A * P * B - 1).rank = (P - 1).rank := by
  have e : A * P * B - 1 = A * (P - 1) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAB]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hAB),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hAB)]

end CFSG

end

namespace CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix

public theorem rank_eq_iff_card_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (r : ℕ) :
    A.rank = r ↔ (Finset.univ.image A.mulVec).card = 2 ^ r := by
  rw [card_image_mulVec]
  exact (Nat.pow_right_injective le_rfl).eq_iff.symm

end CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Matrix

public theorem rank_fromBlocks_zero_block_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (fromBlocks 0 B 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)).rank = B.rank := by
  have hinj : Function.Injective
      fun u : Fin n → ZMod 2 => (Sum.elim u 0 : Fin n ⊕ Fin n → ZMod 2) :=
    fun u u' h => funext fun i => congrFun h (Sum.inl i)
  have h : Finset.univ.image (fromBlocks 0 B 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
      (ZMod 2)).mulVec = (Finset.univ.image B.mulVec).map ⟨_, hinj⟩ := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, exists_exists_eq_and, fromBlocks_mulVec, zero_mulVec,
      zero_add, add_zero]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v ∘ Sum.inr, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨Sum.elim 0 v, by simp⟩
  apply Nat.pow_right_injective (le_refl 2)
  simp only
  rw [← card_image_mulVec, ← card_image_mulVec, h, Finset.card_map]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
