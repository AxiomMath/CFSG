module

public import CFSG.ClassicalInvolution.Orders.OrthogonalCount
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagOrder
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.ClassicalInvolution.PhanB3.S

open CFSG.LieType.Universal.Spin CFSG.ClassicalInvolution
open CFSG.Assembly.LowTwoRank (StatedSp)
open scoped MatrixGroups

theorem exists_nonsquare_of_two_ne_zero {K : Type*} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ ν : K, ¬ IsSquare ν := by
  have hring : ringChar K ≠ 2 := by
    intro h
    apply h2
    have := (ringChar.spec K 2).2 (by rw [h])
    exact_mod_cast this
  exact FiniteField.exists_nonsquare hring

theorem card_orthogonalGroup_quadOdd_two {F : Type} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card (TauCeti.QuadraticMap.orthogonalGroup (quadOdd 2 F)) =
      2 * Nat.card (StatedSp 2 F) := by
  have h := card_orthogonalGroup_quadOdd_of_two_ne_zero h2 2
  rw [CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp]
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have e : Finset.Icc 1 2 = {1, 2} := by decide
  rw [e, Finset.prod_pair (by norm_num)] at h ⊢
  have h1 : 1 ≤ Nat.card F ^ (2 * 1) := Nat.one_le_pow _ _ hq
  have h2' : 1 ≤ Nat.card F ^ (2 * 2) := Nat.one_le_pow _ _ hq
  zify [h1, h2']
  linear_combination h

theorem card_orthogonalGroup_quadOdd_one {F : Type} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card (TauCeti.QuadraticMap.orthogonalGroup (quadOdd 1 F)) =
      2 * Nat.card SL(2, F) := by
  have h := card_orthogonalGroup_quadOdd_of_two_ne_zero h2 1
  rw [card_specialLinear_two]
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have e : Finset.Icc 1 1 = {1} := by decide
  rw [e, Finset.prod_singleton] at h
  have h1 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow _ _ hq
  zify [h1]
  linear_combination h

end CFSG.ClassicalInvolution.PhanB3.S
