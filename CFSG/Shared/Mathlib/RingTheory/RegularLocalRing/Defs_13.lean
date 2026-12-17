module

public import CFSG.ClassicalGroups.UnitaryFlag.GramForm
import CFSG.LinearAlgebra.LinearGroups.UnitaryOrder
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.OddStandard.SmallF3.Omega
open CFSG.LocalAnalysis.ComponentInitial
open scoped Matrix
variable {F : Type} [Field F]

public theorem two_ne_zero_of_unitaryFieldData (h : UnitaryFieldData 3 1 F) : (2 : F) ≠ 0 := by
  intro h2
  have h3 := RankThree.PartOne.SLB4B.RadicalU.three_eq_zero_of_data h
  exact one_ne_zero (show (1 : F) = 0 by linear_combination h3 - h2)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.CGT.PushingUpLit.CGT6X.K7a
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LinearGroups
variable {K : Type} [Field K] {e : ℕ} (h : UnitaryFieldData 2 e K)

public theorem card_gramSU_one :
    Nat.card (gramSU h ((1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) =
      (2 ^ e) ^ 3 * ((2 ^ e) ^ 2 - 1) * ((2 ^ e) ^ 3 + 1) := by
  have hfin : Finite K := h.finite
  have : Fintype K := Fintype.ofFinite K
  have h1 : ((1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := Units.val_one
  have hB : (gramForm h (1 : Matrix (Fin 3) (Fin 3) K)).IsSymm :=
    gramForm_isSymm h (by simp)
  have hBl : (gramForm h (1 : Matrix (Fin 3) (Fin 3) K)).SeparatingLeft :=
    gramForm_separatingLeft h (by simp)
  have hSU := (unitary_full_group_order h hB hBl (Module.finrank_fin_fun K) (by norm_num)).2.1
  rw [h1, card_gramSU]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.prod_pair (by norm_num)] at hSU
  have hr1 : 1 ≤ (2 ^ e) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have : ((Nat.card (sesqSpecialUnitaryGroup (gramForm h (1 : Matrix (Fin 3) (Fin 3) K))) : ℕ) :
      ℤ) = (((2 ^ e) ^ 3 * ((2 ^ e) ^ 2 - 1) * ((2 ^ e) ^ 3 + 1) : ℕ) : ℤ) := by
    rw [hSU]
    push_cast [Nat.cast_sub hr1]
    norm_num
    ring
  exact_mod_cast this

end CFSG.CGT.PushingUpLit.CGT6X.K7a
