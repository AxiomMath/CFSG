module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.NormNum.Prime
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup_3
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_10

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe v

namespace CFSG

theorem SL2_map_injective {k K : Type*} [Field k] [Field K] (f : k →+* K) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := fun A B h =>
  Subtype.ext (Matrix.ext fun i j => f.injective (by
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) K =>
      (M : Matrix (Fin 2) (Fin 2) K) i j) h
    simpa using this))

theorem SL2_not_comm (K : Type*) [Field K] :
    ∃ a b : Matrix.SpecialLinearGroup (Fin 2) K, a * b ≠ b * a := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩,
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩, fun h => ?_⟩
  have h00 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) K =>
    (A : Matrix (Fin 2) (Fin 2) K) 0 0) h
  change (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 =
    (!![1, 0; 1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 at h00
  simp at h00

open scoped MatrixGroups in
open Matrix in
theorem card_SL2_zmod {r : ℕ} [Fact r.Prime] : Nat.card SL(2, ZMod r) = r * (r ^ 2 - 1) := by
  rw [Matrix.card_SL_field (𝔽 := ZMod r), ZMod.card]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hr1 : 1 < r := (Fact.out : r.Prime).one_lt
  have h1 : r ^ 2 - r = r * (r - 1) := by
    rw [Nat.mul_sub, mul_one, sq]
  have h2 : (r ^ 2 - 1) * (r * (r - 1)) = (r - 1) * (r * (r ^ 2 - 1)) := by ring
  rw [h1, h2, Nat.mul_div_cancel_left _ (by omega)]

open Matrix in
theorem card_SL_four_two : Nat.card (SpecialLinearGroup (Fin 4) (ZMod 2)) = 20160 := by
  rw [Matrix.card_SL_field]
  simp [Fin.prod_univ_four]

open Matrix in
theorem card_SL_ge (n : ℕ) {K : Type*} [Field K] [Finite K] (hn : 1 ≤ n) :
    Nat.card K ^ (n * (n - 1)) * (Nat.card K - 1) ^ (n - 1) ≤
      Nat.card (SpecialLinearGroup (Fin n) K) := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Fintype K := Fintype.ofFinite K
  have h1 := Matrix.card_SL_mul_card_units (n := Fin n) (R := K)
  rw [Matrix.card_GL_field, Nat.card_units] at h1
  simp only [← Nat.card_eq_fintype_card] at h1
  set q := Nat.card K with hq
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hprod : (q ^ (n - 1) * (q - 1)) ^ n ≤ ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
    have hc : (q ^ (n - 1) * (q - 1)) ^ n = ∏ _i : Fin n, (q ^ (n - 1) * (q - 1)) := by
      simp [Finset.prod_const]
    rw [hc]
    refine Finset.prod_le_prod (fun i _ => ?_)
    have hi : (i : ℕ) ≤ n - 1 := by have := i.2; omega
    have h2 : q ^ (i : ℕ) ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) hi
    have h3 : q ^ n = q ^ (n - 1) * q := by
      rw [← pow_succ]; congr 1; omega
    rw [h3, Nat.mul_sub, mul_one]
    omega
  have h4 : (q ^ (n - 1) * (q - 1)) ^ n = (q - 1) * (q ^ (n * (n - 1)) * (q - 1) ^ (n - 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm n (n - 1)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have h5 : (q - 1) * (q ^ (n * (n - 1)) * (q - 1) ^ (n - 1)) ≤
      (q - 1) * Nat.card (SpecialLinearGroup (Fin n) K) := by
    rw [← h4, mul_comm (q - 1) _, h1]
    exact hprod
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

theorem card_SL_three_field {F : Type} [Field F] [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 3) F) =
      Nat.card F ^ 3 * (Nat.card F ^ 3 - 1) * (Nat.card F ^ 2 - 1) := by
  let : Fintype F := Fintype.ofFinite F
  have h := Matrix.card_SL_mul_card_units (n := Fin 3) (R := F)
  rw [Matrix.card_GL_field, Nat.card_units, Fin.prod_univ_three, ← Nat.card_eq_fintype_card] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at h
  have hq : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card F - 1)
  rw [h]
  have h1 : 1 ≤ Nat.card F := by omega
  have h2' : Nat.card F ≤ Nat.card F ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : Nat.card F ^ 2 ≤ Nat.card F ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
  have h4 : 1 ≤ Nat.card F ^ 3 := Nat.one_le_pow _ _ h1
  have h5 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow _ _ h1
  zify [h1, h2', h3, h4, h5]
  ring

theorem card_SL_three_four {F : Type} [Field F] [Finite F] (h : Nat.card F = 4) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 3) F) = 60480 := by
  have : Fintype F := Fintype.ofFinite _
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, h]
  decide

theorem card_SL_two_D4 (K : Type*) [Field K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) = Nat.card K * (Nat.card K ^ 2 - 1) := by
  have := Fintype.ofFinite K
  have hK : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card]
  have h1 : Fintype.card K ^ 2 - Fintype.card K = Fintype.card K * (Fintype.card K - 1) := by
    rw [Nat.mul_sub_one, sq]
  rw [h1, show (Fintype.card K ^ 2 - 1) * (Fintype.card K * (Fintype.card K - 1)) =
    (Fintype.card K * (Fintype.card K ^ 2 - 1)) * (Fintype.card K - 1) by ring,
    Nat.mul_div_cancel _ (by omega)]

open Subgroup in
theorem card_center_SL_le_two {K : Type} [Field K] :
    Nat.card (center (Matrix.SpecialLinearGroup (Fin 2) K)) ≤ 2 := by
  have : NeZero (max (Fintype.card (Fin 2)) 1) := ⟨by simp⟩
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity).toEquiv]
  exact (card_rootsOfUnity K _).trans (by simp)

open scoped MatrixGroups in
open Matrix Subgroup in
theorem card_center_SL_two {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    Nat.card (center SL(2, F)) = 2 := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)).toEquiv,
    Fintype.card_fin]
  have : CharP F (ringChar F) := ringChar.charP F
  exact (IsPrimitiveRoot.neg_one (ringChar F) hF).card_rootsOfUnity

theorem card_center_sl2_five :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity).toEquiv,
    show max (Fintype.card (Fin 2)) 1 = 2 by simp]
  exact (IsPrimitiveRoot.neg_one 5 (by norm_num)).card_rootsOfUnity

theorem card_center_slThree {F : Type} [Field F] [Finite F] (hF : Nat.card F = 4) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F)) = 3 := by
  have e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (i := (0 : Fin 3)) (R := F)
  rw [Nat.card_congr e.toEquiv, Fintype.card_fin]
  have hU : Nat.card Fˣ = 3 := by rw [Nat.card_units, hF]
  have htop : rootsOfUnity 3 F = ⊤ := by
    ext u
    simp only [Subgroup.mem_top, iff_true, mem_rootsOfUnity]
    rw [← hU]
    exact pow_card_eq_one'
  rw [htop, Subgroup.card_top, hU]

theorem card_sl2_five : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [Matrix.card_SL_field, Fin.prod_univ_two, ZMod.card]
  norm_num

theorem card_sl2_four {F : Type} [Field F] [Finite F] (hF : Nat.card F = 4) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = 60 := by
  have : Fintype F := Fintype.ofFinite F
  have hF' : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card, hF]
  rw [Matrix.card_SL_field, Fin.prod_univ_two, hF']
  norm_num

theorem card_sl2_of_card_four {F : Type} [Field F] [Fintype F] (hF : Fintype.card F = 4) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = 60 := by
  rw [Matrix.card_SL_field, hF, Fin.prod_univ_two]
  norm_num

theorem card_sl2_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have hq : 1 < p := hp.out.one_lt
  have := Fintype.ofFinite (ZMod p)
  rw [Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    ZMod.card, show p ^ 2 - p = p * (p - 1) by rw [Nat.mul_sub_one, sq], ← mul_assoc,
    Nat.mul_div_cancel _ (by omega), mul_comm]

open Matrix in
theorem card_sl3_five : Nat.card (SpecialLinearGroup (Fin 3) (ZMod 5)) = 372000 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [Matrix.card_SL_field]
  simp [Fin.prod_univ_three, ZMod.card]

open Matrix in
theorem card_sl_five_zmod_two : Nat.card (SpecialLinearGroup (Fin 5) (ZMod 2)) = 9999360 := by
  rw [Matrix.card_SL_field]
  simp [Fin.prod_univ_five]

open Matrix in
theorem card_sl_three {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nat.card (SpecialLinearGroup (Fin 3) K) = 168 := by
  have := Fintype.ofFinite K
  have hKf : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [Matrix.card_SL_field 3]
  simp [Fin.prod_univ_three, hKf]

theorem card_sl_two_ne {F : Type} [Field F] [Finite F] {n : ℕ} (hn : 1 < n)
    (hF : Nat.card F = 2 ^ n) : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) ≠ 168 := by
  have : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 2 ^ n := by rw [← Nat.card_eq_fintype_card, hF]
  rw [Matrix.card_SL_field, Fin.prod_univ_two, hq]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hq4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have e : ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 2 - 2 ^ n) =
      ((2 ^ n) ^ 2 - 1) * 2 ^ n * (2 ^ n - 1) := by
    rw [mul_assoc]; congr 1; rw [Nat.mul_sub_one, sq]
  rw [e, Nat.mul_div_cancel _ (by omega)]
  intro h
  obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
  · norm_num at h
  · have h8 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
    have h64 : 64 ≤ (2 ^ n) ^ 2 := by nlinarith
    have h63 : 63 ≤ (2 ^ n) ^ 2 - 1 := by omega
    have := Nat.mul_le_mul h63 h8
    omega

open scoped commutatorElement MatrixGroups in
theorem card_sl_two_of_card_three {F : Type} [Field F] [Finite F] (h : Nat.card F = 3) :
    Nat.card SL(2, F) = 24 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 3 := by rw [← Nat.card_eq_fintype_card]; exact h
  rw [Matrix.card_SL_field, Fin.prod_univ_two, hq]
  norm_num

theorem card_sl_two_of_fintype (F : Type) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [Matrix.card_SL_field]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  set q := Fintype.card F with hq
  have hq1 : 2 ≤ q := Fintype.one_lt_card
  have h1 : q ^ 2 - q = q * (q - 1) := by
    rw [Nat.mul_sub_one]; ring_nf
  have h2 : (q ^ 2 - 1) * (q * (q - 1)) = (q * (q ^ 2 - 1)) * (q - 1) := by ring
  rw [h1, h2]
  exact Nat.mul_div_cancel _ (by omega)

theorem card_specialLinearGroup_fin_three_eq {K : Type} [Field K] (hK : Nat.card K = 2) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 3) K) = 168 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  classical
  rw [Matrix.card_SL_field, hq]
  decide

theorem card_specialLinearGroup_two {K : Type} [Field K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) = Nat.card K * (Nat.card K ^ 2 - 1) := by
  have := Fintype.ofFinite K
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card, show Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) by rw [Nat.mul_sub_one, sq], ← mul_assoc,
    Nat.mul_div_cancel _ (by omega), mul_comm]

open scoped MatrixGroups commutatorElement in
theorem card_specialLinear_four {F : Type} [Field F] [Finite F] :
    Nat.card SL(4, F) = Nat.card F ^ 6 * (Nat.card F ^ 2 - 1) * (Nat.card F ^ 3 - 1) *
      (Nat.card F ^ 4 - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_four, Nat.card_eq_fintype_card (α := F)]
  generalize Fintype.card F = q at hq ⊢
  apply Nat.div_eq_of_eq_mul_left (by omega)
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : q ≤ q ^ 4 := by
    nlinarith [pow_pos (show 0 < q by omega) 2, pow_pos (show 0 < q by omega) 3]
  have h5 : q ^ 2 ≤ q ^ 4 := by nlinarith [pow_pos (show 0 < q by omega) 2]
  have h6 : q ^ 3 ≤ q ^ 4 := by nlinarith [pow_pos (show 0 < q by omega) 3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have h7 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h7]
  zify [h1, h2, h3, h4, h5, h6, show 1 ≤ q by omega]
  ring

open scoped MatrixGroups in
theorem card_specialLinear_three {F : Type} [Field F] [Finite F] :
    Nat.card SL(3, F) = Nat.card F ^ 3 * (Nat.card F ^ 2 - 1) * (Nat.card F ^ 3 - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_three, Nat.card_eq_fintype_card (α := F)]
  generalize Fintype.card F = q at hq ⊢
  apply Nat.div_eq_of_eq_mul_left (by omega)
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h3 : q ≤ q ^ 3 := by nlinarith [pow_pos (show 0 < q by omega) 2]
  have h4 : q ^ 2 ≤ q ^ 3 := by nlinarith [pow_pos (show 0 < q by omega) 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  zify [h1, h2, h3, h4, show 1 ≤ q by omega]
  ring

open scoped IsMulCommutative in
open Matrix in
theorem center_SL2_eq_bot' {F : Type} [Field F] [CharP F 2] :
    Subgroup.center (SpecialLinearGroup (Fin 2) F) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have hr2 : r ^ 2 = 1 := by simpa using hr
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h0 : (r - 1) ^ 2 = 0 := by linear_combination hr2 + (1 - r) * h2
  have hr1 : r = 1 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
  rw [hr1] at hA'
  have : (A : Matrix (Fin 2) (Fin 2) F) = 1 := by rw [← hA']; simp
  exact Subgroup.mem_bot.2 (Subtype.ext (by simpa using this))

open scoped MatrixGroups in
open Matrix in
theorem center_SL3_eq_bot {K : Type} [Field K] (hcube : ∀ c : K, c ^ 3 = 1 → c = 1) :
    Subgroup.center SL(3, K) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin] at hr
  rw [Subgroup.mem_bot]
  have hr1 : r = 1 := hcube r hr
  apply Subtype.ext
  rw [← hrA, hr1, map_one]
  rfl

theorem center_SL_eq_bot {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) = ⊥ := by
  refine eq_bot_iff.2 fun A hA => ?_
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have hr1 : r = 1 := by
    rw [Fintype.card_fin] at hr
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) r with h | h
    · rw [h, zero_pow (by omega)] at hr
      exact absurd hr zero_ne_one
    · exact h
  rw [Subgroup.mem_bot]
  ext i j
  rw [← hA, hr1]
  simp

open scoped MatrixGroups in
theorem center_eq_one_of_pow_three {K : Type} [Field K] {z : SL(2, K)}
    (hz : z ∈ Subgroup.center SL(2, K)) (h3 : z ^ 3 = 1) : z = 1 := by
  obtain ⟨r, hr2, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  rw [Fintype.card_fin] at hr2
  have hm : (Matrix.scalar (Fin 2) r) ^ 3 = 1 := by
    rw [hrz, ← Matrix.SpecialLinearGroup.coe_pow, h3, Matrix.SpecialLinearGroup.coe_one]
  rw [← map_pow] at hm
  have hr3 : r ^ 3 = 1 := by
    have h1 : Matrix.scalar (Fin 2) (r ^ 3) = Matrix.scalar (Fin 2) (1 : K) := by
      rw [map_one]
      exact hm
    exact Matrix.scalar_inj.mp h1
  have hr1 : r = 1 := by
    rw [pow_succ, hr2, one_mul] at hr3
    exact hr3
  apply Subtype.ext
  rw [← hrz, hr1, map_one]
  rfl

open scoped MatrixGroups in
theorem center_mul_self {F : Type} [Field F] {A : SL(2, F)}
    (hA : A ∈ Subgroup.center SL(2, F)) : A * A = 1 := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, ← hrA, ← map_mul, ← pow_two, hr, map_one,
    Matrix.SpecialLinearGroup.coe_one]

open scoped MatrixGroups in
theorem center_pow_three {F : Type} [Field F] :
    ∀ c ∈ Subgroup.center SL(3, F), c ^ 3 = 1 := by
  intro c hc
  obtain ⟨r, hr, hc'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hc', ← map_pow, hr, map_one,
    Matrix.SpecialLinearGroup.coe_one]

theorem center_sl2_eq_bot_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin] at hr
  have h1 : (r - 1) ^ 2 = 0 := by linear_combination hr + (1 - r) * h2
  have hr1 : r = 1 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hrA, hr1]
  simp

open scoped MatrixGroups commutatorElement in
set_option linter.unusedSectionVars false in
theorem center_sl3_eq_bot {F : Type} [Field F] [Finite F] (hF : Nat.card F = 3) :
    Subgroup.center SL(3, F) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA
  obtain ⟨r, hr, hAr⟩ := hA
  rw [Subgroup.mem_bot]
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 3 := by rw [← Nat.card_eq_fintype_card]; exact hF
  have h1 : r ^ 3 = r := by rw [← hcard]; exact FiniteField.pow_card r
  have hr3 : r ^ Fintype.card (Fin 3) = 1 := hr
  simp only [Fintype.card_fin] at hr3
  have hr1 : r = 1 := by rw [← h1]; exact hr3
  subst hr1
  apply Subtype.ext
  rw [← hAr]
  simp

open Matrix in
theorem center_specialLinear_three_zmod_five_eq_bot : Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 5)) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at hr
  have h3 : ∀ r : ZMod 5, r ^ 3 = 1 → r = 1 := by decide
  rw [Subgroup.mem_bot]
  ext i j
  rw [← hrA, h3 r hr, map_one]
  rfl

theorem center_specialLinear_two_eq_bot (K : Type) [Field K] [CharP K 2] :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun A hA => ?_
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin] at hr
  have h : (r - 1) ^ 2 = 0 := by
    linear_combination hr + (1 - r) * (CharP.cast_eq_zero K 2)
  have hr1 : r = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  refine Subtype.ext ?_
  rw [← hrA, hr1, map_one]
  rfl

theorem eq_of_forall_mulVec {K : Type} [Field K] {A B : Matrix.SpecialLinearGroup (Fin 2) K}
    (h : ∀ w, (A : Matrix (Fin 2) (Fin 2) K).mulVec w = (B : Matrix (Fin 2) (Fin 2) K).mulVec w) :
    A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

open scoped MatrixGroups in
theorem eq_of_mul_self : ∀ g : SL(2, ZMod 3), g * g = 1 → g = 1 ∨ g = -1 := by decide

theorem eq_one_of_entries {F : Type} [Field F] {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (h00 : (g : Matrix (Fin 2) (Fin 2) F) 0 0 = 1)
    (h01 : (g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0)
    (h10 : (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1) :
    g = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

open scoped Matrix commutatorElement in
theorem eq_one_of_mulVec_ch6 {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {g : Matrix.SpecialLinearGroup (Fin 2) F} {k : ℕ} (hk : g ^ 3 ^ k = 1) {v : Fin 2 → F}
    (hv : v ≠ 0) (hg : (g : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v) : g = 1 := by
  have hgg : g * g = 1 := by
    have hdet : (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    set a := (g : Matrix (Fin 2) (Fin 2) F) 0 0
    set b := (g : Matrix (Fin 2) (Fin 2) F) 0 1
    set c := (g : Matrix (Fin 2) (Fin 2) F) 1 0
    set d := (g : Matrix (Fin 2) (Fin 2) F) 1 1
    have e0 : (a + d) * v 0 = 0 := by
      linear_combination (1 - d) * h0 + b * h1 + v 0 * hdet + v 0 * h2
    have e1 : (a + d) * v 1 = 0 := by
      linear_combination c * h0 + (1 - a) * h1 + v 1 * hdet + v 1 * h2
    have hs : a + d = 0 := by
      by_contra hs
      apply hv
      funext i
      fin_cases i
      · exact (mul_eq_zero.mp e0).resolve_left hs
      · exact (mul_eq_zero.mp e1).resolve_left hs
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true]
    · linear_combination a * hs - hdet - h2
    · linear_combination b * hs
    · linear_combination c * hs
    · linear_combination d * hs - hdet - h2
  have h1 : g ^ 2 = 1 := by rw [sq]; exact hgg
  have h3 : orderOf g ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h4 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h1
  have hcop : Nat.Coprime (3 ^ k) 2 := Nat.Coprime.pow_left _ (by norm_num)
  have h5 : orderOf g ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h3 h4
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h5)

open scoped MatrixGroups in
set_option linter.unusedSectionVars false in
theorem eq_one_or_neg_of_mul_self {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {A : SL(2, F)} (hA : A * A = 1) :
    A = 1 ∨ A = -1 := by
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  have hA' := congrArg (fun X : SL(2, F) => (X : Matrix (Fin 2) (Fin 2) F)) hA
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at hA'
  have e00 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 0 +
      (A : Matrix (Fin 2) (Fin 2) F) 0 1 * (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA' 0) 0
  have e01 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 1 +
      (A : Matrix (Fin 2) (Fin 2) F) 0 1 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA' 0) 1
  have e10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 0 +
      (A : Matrix (Fin 2) (Fin 2) F) 1 1 * (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA' 1) 0
  have e11 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 1 +
      (A : Matrix (Fin 2) (Fin 2) F) 1 1 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hA' 1) 1
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  by_cases hs : a + d = 0
  · exfalso
    have hd : d = -a := by linear_combination hs
    rw [hd] at e11 hdet
    apply h2
    linear_combination (-1 : F) * e00 - hdet
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_right hs
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.1 this).resolve_right hs
    rw [hb, hc] at e00 e11 hdet
    have ha : a * a = 1 := by linear_combination e00
    have hd2 : d * d = 1 := by linear_combination e11
    rcases mul_self_eq_one_iff.1 ha with h | h
    · have hd1 : d = 1 := by
        rcases mul_self_eq_one_iff.1 hd2 with h' | h'
        · exact h'
        · exfalso; rw [h, h'] at hdet; apply h2; linear_combination -hdet
      left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, h, hd1, hb, hc]
    · have hd1 : d = -1 := by
        rcases mul_self_eq_one_iff.1 hd2 with h' | h'
        · exfalso; rw [h, h'] at hdet; apply h2; linear_combination -hdet
        · exact h'
      right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, h, hd1, hb, hc, Matrix.SpecialLinearGroup.coe_neg]

theorem exists_SL_mulVec_eq {F : Type*} [Field F] {v w : Fin 2 → F} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) F,
      (g : Matrix (Fin 2) (Fin 2) F).mulVec v = w := by
  have key : ∀ {v : Fin 2 → F}, v ≠ 0 → ∃ g : Matrix.SpecialLinearGroup (Fin 2) F,
      (g : Matrix (Fin 2) (Fin 2) F).mulVec v = ![1, 0] := by
    intro v hv
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1]
      refine ⟨⟨!![0, (v 1)⁻¹; -(v 1), 0], ?_⟩, ?_⟩
      · simp [Matrix.det_fin_two_of, h1]
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
    · refine ⟨⟨!![(v 0)⁻¹, 0; -(v 1), v 0], ?_⟩, ?_⟩
      · simp [Matrix.det_fin_two_of, h0]
      · ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
  obtain ⟨g₁, h₁⟩ := key hv
  obtain ⟨g₂, h₂⟩ := key hw
  refine ⟨g₂⁻¹ * g₁, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h₁, ← h₂,
    Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem exists_orderOf_three_sl2 {F : Type*} [Field F] (h2 : (1 : F) + 1 = 0) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) F, orderOf A = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdet : Matrix.det !![(0 : F), 1; 1, 1] = 1 := by
    rw [Matrix.det_fin_two_of]
    have : (-1 : F) = 1 := neg_eq_iff_add_eq_zero.mpr h2
    simpa using this
  let A : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; 1, 1], hdet⟩
  have hA : (A : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 1, 1] := rfl
  have h3 : (!![(0 : F), 1; 1, 1] : Matrix (Fin 2) (Fin 2) F) ^ 3 = 1 := by
    rw [pow_three, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [h2]
  refine ⟨A, orderOf_eq_prime ?_ ?_⟩
  · ext i j
    rw [Matrix.SpecialLinearGroup.coe_pow, hA, h3, Matrix.SpecialLinearGroup.coe_one]
  · intro h
    have h' := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) F =>
      (B : Matrix (Fin 2) (Fin 2) F) 0 0) h
    simp only [hA, Matrix.SpecialLinearGroup.coe_one] at h'
    simp at h'

theorem exists_sl2_mulVec_eq {F : Type} [Field F] {a₀ a₁ : Fin 2 → F} (h₀ : a₀ ≠ 0) (h₁ : a₁ ≠ 0) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) F,
      (M : Matrix (Fin 2) (Fin 2) F).mulVec a₀ = a₁ := by
  have key : ∀ v : Fin 2 → F, v ≠ 0 →
      ∃ M : Matrix.SpecialLinearGroup (Fin 2) F,
        (M : Matrix (Fin 2) (Fin 2) F).mulVec (Pi.single 0 1) = v := by
    intro v hv
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h; apply hv; ext i; fin_cases i <;> simp [h0, h]
      refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], ?_⟩, ?_⟩
      · rw [Matrix.det_fin_two_of]; field_simp; ring
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
    · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], ?_⟩, ?_⟩
      · rw [Matrix.det_fin_two_of]; field_simp; ring
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨M₀, hM₀⟩ := key a₀ h₀
  obtain ⟨M₁, hM₁⟩ := key a₁ h₁
  refine ⟨M₁ * M₀⁻¹, ?_⟩
  have e1 : ((M₀⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec a₀ =
      Pi.single 0 1 := by
    rw [← hM₀, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e1, hM₁]

theorem exists_sl_mulVec_one_zero_eq {F : Type} [Field F] {w : Fin 2 → F} (hw : w ≠ 0) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) F,
      (M : Matrix (Fin 2) (Fin 2) F).mulVec ![1, 0] = w := by
  by_cases ha : w 0 = 0
  · have hb : w 1 ≠ 0 := fun hb => hw (funext fun i => by fin_cases i <;> simp [ha, hb])
    refine ⟨⟨!![0, -(w 1)⁻¹; w 1, 0], by simp [Matrix.det_fin_two, hb]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [ha, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨⟨!![w 0, 0; w 1, (w 0)⁻¹], by simp [Matrix.det_fin_two, ha]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem isCyclic_center_SL (n : ℕ) (K : Type*) [Field K] :
    IsCyclic (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) := by
  have : NeZero (max (Fintype.card (Fin n)) 1) := ⟨by omega⟩
  exact isCyclic_of_surjective
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := K)).symm
    (MulEquiv.surjective _)

open scoped MatrixGroups in
theorem kl_q8_mul : ∀ a b : SL(2, ZMod 3), a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide

open scoped MatrixGroups in
theorem map_neg_one_sl2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.SpecialLinearGroup.map f (-1 : SL(2, R)) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.map_apply_coe]

open scoped MatrixGroups in
theorem mem_center_of_sq_eq_one {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {y : SL(2, F)}
    (hy : y ^ 2 = 1) : y ∈ Subgroup.center SL(2, F) := by
  have hm : (y : Matrix (Fin 2) (Fin 2) F) * y = 1 := by
    have := congrArg (fun z : SL(2, F) => (z : Matrix (Fin 2) (Fin 2) F)) hy
    simpa [pow_two] using this
  have hdet : (y : Matrix (Fin 2) (Fin 2) F).det = 1 := y.2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  set a := (y : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (y : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (y : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (y : Matrix (Fin 2) (Fin 2) F) 1 1
  by_cases had : a + d = 0
  · exfalso
    have hd : d = -a := by linear_combination had
    apply h2
    rw [hd] at hdet
    linear_combination -e00 - hdet
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right had
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right had
    have ha1 : a * a = 1 := by rw [hb] at e00; linear_combination e00
    have hda : d = a := by
      have : a * (d - a) = 0 := by rw [hb, hc] at hdet; linear_combination hdet - ha1
      have ha0 : a ≠ 0 := fun h => by rw [h] at ha1; simp at ha1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha0)
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨a, ?_, ?_⟩
    · rw [Fintype.card_fin, pow_two]; exact ha1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, a, b, c, d, hb, hc, hda]

open scoped MatrixGroups in
open Matrix in
theorem mul_eq_mul_of_isDiag {F : Type} [Field F] {u v : SL(3, F)}
    (hu : ((u : SL(3, F)) : Matrix (Fin 3) (Fin 3) F).IsDiag)
    (hv : ((v : SL(3, F)) : Matrix (Fin 3) (Fin 3) F).IsDiag) :
    u * v = v * u := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← hu.diagonal_diag, ← hv.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

open Matrix in
theorem mul_inv_coe {k : ℕ} {K : Type*} [Field K] (g : SpecialLinearGroup (Fin k) K) :
    (g : Matrix (Fin k) (Fin k) K) *
      ((g⁻¹ : SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K) = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

open scoped MatrixGroups Pointwise commutatorElement in
theorem mul_neg_one_comm {F : Type} [Field F] (g : SL(2, F)) : g * (-1) = (-1) * g := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_neg]

open scoped MatrixGroups in
open scoped Matrix in
theorem mul_self_eq_one_of_fix_ch6 {k : Type*} [Field k] (h2 : (2 : k) = 0)
    (M : SL(2, k)) {v : Fin 2 → k} (hv : v ≠ 0)
    (hM : (M : Matrix (Fin 2) (Fin 2) k) *ᵥ v = v) :
    M * M = 1 := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) k).det = 1 := M.2
  have hker : ((M : Matrix (Fin 2) (Fin 2) k) - 1) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hM, Matrix.one_mulVec, sub_self]
  have hd0 : ((M : Matrix (Fin 2) (Fin 2) k) - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, hker⟩
  rw [Matrix.det_fin_two] at hd0 hdet
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, sub_zero] at hd0
  set a := (M : Matrix (Fin 2) (Fin 2) k) 0 0 with ha
  set b := (M : Matrix (Fin 2) (Fin 2) k) 0 1 with hb
  set c := (M : Matrix (Fin 2) (Fin 2) k) 1 0 with hc
  set d := (M : Matrix (Fin 2) (Fin 2) k) 1 1 with hd
  have had : a + d = 0 := by linear_combination (hdet - hd0) + h2
  have hda : d = a := by linear_combination had - a * h2
  apply Subtype.ext
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdet - a * hda + (b * c) * h2
  · linear_combination b * had
  · linear_combination c * had
  · linear_combination hdet + d * hda + (b * c) * h2

theorem mul_self_eq_one_of_mulVec_eq {F : Type} [Field F] [CharP F 2]
    {g : Matrix.SpecialLinearGroup (Fin 2) F} {v : Fin 2 → F} (hv : v ≠ 0)
    (hg : (g : Matrix (Fin 2) (Fin 2) F).mulVec v = v) : g * g = 1 := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) F).det = 1 := Matrix.SpecialLinearGroup.det_coe g
  have hker : ((g : Matrix (Fin 2) (Fin 2) F) - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hg, sub_self]
  have hdet0 : ((g : Matrix (Fin 2) (Fin 2) F) - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
  rw [Matrix.det_fin_two] at hdet hdet0
  simp only [Matrix.sub_apply, Matrix.one_apply] at hdet0
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp at hdet0
  have hsum : (g : Matrix (Fin 2) (Fin 2) F) 0 0 + (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
    linear_combination hdet - hdet0 + h2
  have hd : (g : Matrix (Fin 2) (Fin 2) F) 1 1 = (g : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    have : (g : Matrix (Fin 2) (Fin 2) F) 1 1 = -(g : Matrix (Fin 2) (Fin 2) F) 0 0 := by
      linear_combination hsum
    rw [this, CharTwo.neg_eq]
  rw [hd] at hdet
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
  · linear_combination hdet +
      ((g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0) * h2
  · linear_combination
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 0 1) * h2
  · linear_combination
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 0) * h2
  · linear_combination hdet +
      ((g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0) * h2

theorem natCard_center_sl2_eq_two {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) = 2 := by
  classical
  have hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := by
    intro h
    have h1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) F =>
      (A : Matrix (Fin 2) (Fin 2) F) 0 0) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] at h1
    simp at h1
    exact h2 (by linear_combination -h1)
  have hmem : ∀ A : Matrix.SpecialLinearGroup (Fin 2) F,
      A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ A = 1 ∨ A = -1 := by
    intro A
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨r, hr, hrA⟩
      rw [Fintype.card_fin] at hr
      rcases sq_eq_one_iff.mp hr with rfl | rfl
      · left
        ext i j
        rw [← hrA]
        fin_cases i <;> fin_cases j <;> simp
      · right
        ext i j
        rw [← hrA]
        fin_cases i <;> fin_cases j <;> simp
    · rintro (rfl | rfl)
      · refine ⟨1, by simp, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      · refine ⟨-1, by norm_num, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨1, (hmem 1).mpr (Or.inl rfl)⟩, ⟨-1, (hmem (-1)).mpr (Or.inr rfl)⟩,
    fun h => hneg (congrArg Subtype.val h).symm, ?_⟩
  ext ⟨A, hA⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases (hmem A).mp hA with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

open scoped MatrixGroups commutatorElement in
theorem neg_one_central : ∀ g : SL(2, ZMod 3), g * (-1) = (-1) * g := by decide +kernel

open scoped MatrixGroups commutatorElement in
set_option linter.unusedSectionVars false in
theorem neg_one_eq_commutator_sl2 {F : Type} [Field F] [Finite F] (hF : Nat.card F = 3) :
    ∃ A B : SL(2, F), ⁅A, B⁆ = (-1 : SL(2, F)) := by
  have h3 : (3 : F) = 0 := by
    have h : Nat.card F • (1 : F) = 0 := card_nsmul_eq_zero'
    rw [hF] at h
    simpa using h
  obtain ⟨A, hA⟩ : ∃ A : SL(2, F), (A : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] :=
    ⟨⟨_, by simp [Matrix.det_fin_two]⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : SL(2, F), (B : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 1, -1] :=
    ⟨⟨_, by simp [Matrix.det_fin_two]; linear_combination (-1 : F) * h3⟩, rfl⟩
  have hAi : ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two]
    simp
  have hBi : ((B⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![-1, -1; -1, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hB, Matrix.adjugate_fin_two]
    simp
  refine ⟨A, B, ?_⟩
  apply Subtype.ext
  rw [commutatorElement_def]
  simp only [Matrix.SpecialLinearGroup.coe_mul, hA, hB, hAi, hBi, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination (1 : F) * h3

open scoped MatrixGroups in
theorem neg_one_mul_neg_one_sl2 {F : Type} [Field F] : (-1 : SL(2, F)) * -1 = 1 := by
  apply Subtype.ext
  simp

open scoped MatrixGroups commutatorElement in
theorem neg_one_mul_self : (-1 : SL(2, ZMod 3)) * (-1) = 1 := by decide +kernel

theorem nontrivial_sl2 (F : Type*) [Field F] : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) F) :=
  ⟨⟨1, ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩, fun h => by
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) F =>
      (g : Matrix (Fin 2) (Fin 2) F) 0 1) h
    simp at this⟩⟩

open scoped MatrixGroups in
open Matrix in
theorem orderOf_neg_one_sl23 : orderOf (-1 : SL(2, ZMod 3)) = 2 := by
  refine orderOf_eq_prime (by decide +kernel) (by decide +kernel)

theorem orthPlus_sl_mulVec_inv_mulVec {K : Type} [Field K] (A : Matrix.SpecialLinearGroup (Fin 2) K)
    (v : Fin 2 → K) :
    (A : Matrix (Fin 2) (Fin 2) K).mulVec
      (((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem sl23_card : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

open scoped MatrixGroups in
theorem sl23_neg_one_ne_one : (-1 : SL(2, ZMod 3)) ≠ 1 := by
  decide +kernel

open scoped MatrixGroups in
theorem sl23_sq_unique :
    ∀ s s' : SL(2, ZMod 3), s * s = 1 → s' * s' = 1 → s ≠ 1 → s' ≠ 1 → s = s' := by
  decide +kernel

open scoped MatrixGroups in
theorem sl2Three_exists_orderOf_three : ∃ t : SL(2, ZMod 3), orderOf t = 3 := by
  have h : ∃ t : SL(2, ZMod 3), t ^ 3 = 1 ∧ t ≠ 1 := by decide +kernel
  obtain ⟨t, h3, h1⟩ := h
  exact ⟨t, orderOf_eq_prime h3 h1⟩

open scoped MatrixGroups in
theorem sl2Three_index_ne_two (H : Subgroup SL(2, ZMod 3)) : H.index ≠ 2 := by
  intro h
  have : H.Normal := Subgroup.normal_of_index_eq_two h
  have key : ∀ g : SL(2, ZMod 3), ∃ a b : SL(2, ZMod 3), g = a ^ 2 * b ^ 2 := by decide +kernel
  have hsq : ∀ a : SL(2, ZMod 3), a ^ 2 ∈ H := fun a => by
    have := Subgroup.pow_index_mem H a
    rwa [h] at this
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, b, rfl⟩ := key g
    exact H.mul_mem (hsq a) (hsq b)
  rw [htop, Subgroup.index_top] at h
  exact absurd h (by norm_num)

theorem sl2_comm_cube : ∀ s t : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), s ^ 3 = 1 → s ≠ 1 →
    t ^ 2 = 1 → t ≠ 1 → (s * t * s⁻¹ * t⁻¹) ^ 3 = 1 ∧ s * t * s⁻¹ * t⁻¹ ≠ 1 := by
  decide

theorem sl2_eq_one_of_commute {K : Type} [Field K] [CharP K 2]
    {b : Matrix.SpecialLinearGroup (Fin 2) K} (hb : ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
      b * A = A * b) : b = 1 := by
  have hcent : b ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) :=
    Subgroup.mem_center_iff.2 fun g => (hb g).symm
  obtain ⟨r, hr, hrb⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hcent
  have hr2 : r ^ 2 = 1 := by simpa using hr
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hr1 : r = 1 := by
    have h0 : (r - 1) ^ 2 = 0 := by linear_combination hr2 + (1 - r) * h2
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
  subst hr1
  apply Subtype.ext
  rw [← hrb]
  simp

theorem sl2_eq_one_of_mulVec {K : Type} [Field K] (γ : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : ∀ w : Fin 2 → K, (γ : Matrix (Fin 2) (Fin 2) K).mulVec w = w) : γ = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simp at this
  rw [this, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Pi.single_apply]

theorem sl2_eq_one_or_neg_one_of_mul_self {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    {X : Matrix.SpecialLinearGroup (Fin 2) E} (hX : X * X = 1) : X = 1 ∨ X = -1 := by
  have hdet : (X : Matrix (Fin 2) (Fin 2) E).det = 1 := X.2
  rw [Matrix.det_fin_two] at hdet
  have hm : (X : Matrix (Fin 2) (Fin 2) E) * X = 1 := by
    have := congrArg (fun Y : Matrix.SpecialLinearGroup (Fin 2) E =>
      (Y : Matrix (Fin 2) (Fin 2) E)) hX
    simpa using this
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  have hs : (X : Matrix (Fin 2) (Fin 2) E) 0 0 + (X : Matrix (Fin 2) (Fin 2) E) 1 1 ≠ 0 := by
    intro hs
    apply h2
    linear_combination -e00 - hdet + (X : Matrix (Fin 2) (Fin 2) E) 0 0 * hs
  have hb : (X : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 := by
    have : (X : Matrix (Fin 2) (Fin 2) E) 0 1 *
        ((X : Matrix (Fin 2) (Fin 2) E) 0 0 + (X : Matrix (Fin 2) (Fin 2) E) 1 1) = 0 := by
      linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right hs
  have hc : (X : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := by
    have : (X : Matrix (Fin 2) (Fin 2) E) 1 0 *
        ((X : Matrix (Fin 2) (Fin 2) E) 0 0 + (X : Matrix (Fin 2) (Fin 2) E) 1 1) = 0 := by
      linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right hs
  have haa : (X : Matrix (Fin 2) (Fin 2) E) 0 0 * (X : Matrix (Fin 2) (Fin 2) E) 0 0 = 1 := by
    rw [hb] at e00
    linear_combination e00
  have had : (X : Matrix (Fin 2) (Fin 2) E) 0 0 * (X : Matrix (Fin 2) (Fin 2) E) 1 1 = 1 := by
    rw [hb] at hdet
    linear_combination hdet
  have hda : (X : Matrix (Fin 2) (Fin 2) E) 1 1 = (X : Matrix (Fin 2) (Fin 2) E) 0 0 := by
    linear_combination (X : Matrix (Fin 2) (Fin 2) E) 0 0 * had -
      (X : Matrix (Fin 2) (Fin 2) E) 1 1 * haa
  rcases mul_self_eq_one_iff.mp haa with ha1 | ha1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hda, ha1]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hda, ha1]

theorem sl2_exists_three : ∃ a : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), a ^ 3 = 1 ∧ a ≠ 1 := by
  decide

theorem sl2_inv_mulVec_mulVec {K : Type} [Field K] (A : Matrix.SpecialLinearGroup (Fin 2) K)
    (v : Fin 2 → K) :
    ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec
      ((A : Matrix (Fin 2) (Fin 2) K).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem sl2_involution_unique (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
    (hg : g ^ 2 = 1) (hg1 : g ≠ 1) (hh : h ^ 2 = 1) (hh1 : h ≠ 1) : g = h := by
  revert g h
  decide

theorem sl2_mul_self_eq_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {A : Matrix.SpecialLinearGroup (Fin 2) F} (hA : A * A = 1) :
    (A : Matrix (Fin 2) (Fin 2) F) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) F) = -1 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 1 := A.2
  have hsq : (A : Matrix (Fin 2) (Fin 2) F) * A = 1 := congrArg Subtype.val hA
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hsq 0) 0
  have e01 := congrFun (congrFun hsq 0) 1
  have e10 := congrFun (congrFun hsq 1) 0
  have e11 := congrFun (congrFun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  by_cases had : a + d = 0
  · exfalso
    apply h2
    have hd : d = -a := by linear_combination had
    rw [hd] at hdet e11
    linear_combination -e00 - hdet
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right had
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right had
    rw [hb] at e00 e11 hdet
    rw [hc] at e00 e11 hdet
    have ha2 : a * a = 1 := by linear_combination e00
    have had1 : a * d = 1 := by linear_combination hdet
    have hda : d = a := by
      have h1 : a * (d - a) = 0 := by linear_combination had1 - ha2
      have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at ha2; exact one_ne_zero ha2.symm
      linear_combination (mul_eq_zero.mp h1).resolve_left ha0
    have hd1 : d = a := hda
    rcases mul_self_eq_one_iff.mp ha2 with h1 | h1
    · left
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using h1
      · simpa using hb
      · simpa using hc
      · exact (hd1.trans h1).trans (by simp)
    · right
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using h1
      · simpa using hb
      · simpa using hc
      · exact (hd1.trans h1).trans (by simp)

theorem sl2_mul_self_of_comm {F : Type*} [Field F] [CharP F 2]
    {t y : Matrix.SpecialLinearGroup (Fin 2) F} (ht : t * t = 1) (ht1 : t ≠ 1)
    (hy : y * t = t * y) : y * y = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hdt : t 0 0 * t 1 1 - t 0 1 * t 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact t.2
  have hdy : y 0 0 * y 1 1 - y 0 1 * y 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact y.2
  have htt : (t : Matrix (Fin 2) (Fin 2) F) * t = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ht, Matrix.SpecialLinearGroup.coe_one]
  have hyt : (y : Matrix (Fin 2) (Fin 2) F) * t = t * y := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hy, Matrix.SpecialLinearGroup.coe_mul]
  have e00 : t 0 0 * t 0 0 + t 0 1 * t 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun htt 0) 0
  have e01 : t 0 0 * t 0 1 + t 0 1 * t 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun htt 0) 1
  have e10 : t 1 0 * t 0 0 + t 1 1 * t 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun htt 1) 0
  have e11 : t 1 0 * t 0 1 + t 1 1 * t 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun htt 1) 1
  have f01 : y 0 0 * t 0 1 + y 0 1 * t 1 1 = t 0 0 * y 0 1 + t 0 1 * y 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hyt 0) 1
  have f10 : y 1 0 * t 0 0 + y 1 1 * t 1 0 = t 1 0 * y 0 0 + t 1 1 * y 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hyt 1) 0
  have hsum : t 0 0 + t 1 1 = 0 := by
    by_contra hs
    have ha : t 0 0 = 0 := by
      have : (t 0 0 + t 1 1) * t 0 0 = 0 := by linear_combination e00 + hdt + h2
      exact (mul_eq_zero.mp this).resolve_left hs
    have hd : t 1 1 = 0 := by
      have : (t 0 0 + t 1 1) * t 1 1 = 0 := by linear_combination hdt + e11 + h2
      exact (mul_eq_zero.mp this).resolve_left hs
    have hb : t 0 1 = 0 := by
      have : (t 0 0 + t 1 1) * t 0 1 = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_left hs
    rw [ha, hd, hb] at hdt
    simp at hdt
  have hda : t 1 1 = t 0 0 := by linear_combination hsum - t 0 0 * h2
  have hps : y 0 0 = y 1 1 := by
    have hb : t 0 1 * (y 0 0 - y 1 1) = 0 := by linear_combination f01 - y 0 1 * hda
    have hc : t 1 0 * (y 1 1 - y 0 0) = 0 := by linear_combination f10 + y 1 0 * hda
    by_cases hb0 : t 0 1 = 0
    · by_cases hc0 : t 1 0 = 0
      · exfalso
        apply ht1
        have ha2 : (t 0 0 - 1) ^ 2 = 0 := by
          rw [hb0, hda] at hdt
          linear_combination hdt + (1 - t 0 0) * h2
        have ha : t 0 0 = 1 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha2
          linear_combination this
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc0, hda]
      · have := (mul_eq_zero.mp hc).resolve_left hc0
        linear_combination -this
    · have := (mul_eq_zero.mp hb).resolve_left hb0
      linear_combination this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdy + y 0 0 * hps + y 0 1 * y 1 0 * h2
  · linear_combination y 0 1 * y 0 0 * h2 - y 0 1 * hps
  · linear_combination y 1 0 * y 0 0 * h2 - y 1 0 * hps
  · linear_combination hdy - y 1 1 * hps + y 0 1 * y 1 0 * h2

theorem sl2_noncomm (K : Type) [Field K] :
    ∃ a b : Matrix.SpecialLinearGroup (Fin 2) K, a * b ≠ b * a := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩, fun h => ?_⟩
  have h00 : (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 =
      (!![1, 0; 1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 :=
    congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem sl2_not_comm (F : Type) [Field F] :
    ¬ ∀ A B : Matrix.SpecialLinearGroup (Fin 2) F, A * B = B * A := by
  intro h
  let A : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let B : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have := congrArg (fun C : Matrix.SpecialLinearGroup (Fin 2) F =>
    (C : Matrix (Fin 2) (Fin 2) F) 0 0) (h A B)
  simp only [Matrix.SpecialLinearGroup.coe_mul] at this
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this

open scoped MatrixGroups in
theorem sl2_pow_24 : ∀ y : SL(2, ZMod 3), y ^ 24 = 1 := by decide +kernel

theorem sl2_pow_six : ∀ s : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), s ^ 6 = 1 := by
  decide

open scoped Pointwise in
open Matrix in
theorem sl2_sq_eq_one_of_pow_four {F : Type*} [Field F] [CharP F 2]
    (x : SpecialLinearGroup (Fin 2) F) (h : x ^ 4 = 1) : x ^ 2 = 1 := by
  have hdet : (x : Matrix (Fin 2) (Fin 2) F) 0 0 * (x : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (x : Matrix (Fin 2) (Fin 2) F) 0 1 * (x : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact x.2
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  generalize hM : (x : Matrix (Fin 2) (Fin 2) F) = M at hdet
  have hsq : M ^ 2 = (M 0 0 + M 1 1) • M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hdet - htwo
    · ring
    · ring
    · linear_combination -hdet - htwo
  have h4 : M ^ 4 = 1 := by
    rw [← hM]
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) h
    simpa using this
  have hM4 : M ^ 4 = ((M 0 0 + M 1 1) • M + 1) * ((M 0 0 + M 1 1) • M + 1) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq]
  have e := hM4.symm.trans h4
  have e00 := congrFun (congrFun e 0) 0
  have e11 := congrFun (congrFun e 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
  have ht4 : (M 0 0 + M 1 1) ^ 4 = 0 := by
    linear_combination e00 + e11 + ((M 0 0 + M 1 1) ^ 2 * M 0 0 * M 1 1 -
      (M 0 0 + M 1 1) * M 0 0 - (M 0 0 + M 1 1) * M 1 1 -
      (M 0 0 + M 1 1) ^ 2 * M 0 1 * M 1 0) * htwo
  have ht : M 0 0 + M 1 1 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp ht4
  ext i j
  have := congrFun (congrFun hsq i) j
  rw [ht, zero_smul, zero_add] at this
  simpa [← hM] using this

open scoped MatrixGroups in
theorem sl2_three_pow_twelve : ∀ x : SL(2, ZMod 3), x ^ 12 = 1 := by
  decide

open scoped MatrixGroups in
theorem sl3_center_pow_three {F : Type*} [Field F] {x : SL(3, F)}
    (hx : x ∈ Subgroup.center SL(3, F)) : x ^ 3 = 1 := by
  obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
  have h3 : r ^ 3 = 1 := by simpa using hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hrx, ← map_pow, h3, map_one]
  rfl

open scoped MatrixGroups in
theorem sl_fin_exists_order_three : ∃ g : SL(2, ZMod 3), g ^ 3 = 1 ∧ g ≠ 1 := by decide +kernel

open scoped MatrixGroups in
open Matrix in
theorem sl_hom_ext {F : Type} [Field F] {G : Type*} [Group G] {ψ₁ ψ₂ : SL(3, F) →* G}
    (h : ∀ (i j : Fin 3) (hij : i ≠ j) (c : F),
      ψ₁ (Matrix.SpecialLinearGroup.transvection hij c) =
        ψ₂ (Matrix.SpecialLinearGroup.transvection hij c)) : ψ₁ = ψ₂ := by
  have hle : Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
      Matrix.TransvectionStruct (Fin 3) F → SL(3, F))) ≤ ψ₁.eqLocus ψ₂ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    show ψ₁ (Matrix.TransvectionStruct.toSpecialLinearGroup ⟨i, j, hij, c⟩) =
      ψ₂ (Matrix.TransvectionStruct.toSpecialLinearGroup ⟨i, j, hij, c⟩)
    rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
    exact h i j hij c
  rw [Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field] at hle
  exact MonoidHom.ext fun x => hle (Subgroup.mem_top x)

theorem sl_map_map {F : Type} [Field F] (f g : F ≃+* F)
    (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    Matrix.SpecialLinearGroup.map f.toRingHom (Matrix.SpecialLinearGroup.map g.toRingHom M) =
      Matrix.SpecialLinearGroup.map (f * g).toRingHom M := by
  apply Subtype.ext
  ext i j
  rfl

theorem sl_transpose_transpose {K : Type} [Field K]
    (A : Matrix.SpecialLinearGroup (Fin 2) K) : A.transpose.transpose = A :=
  Subtype.ext (Matrix.transpose_transpose _)

theorem sq_add_self_add_one_eq_zero_of_pow_three {F : Type*} [Field F] {x : Matrix.SpecialLinearGroup (Fin 2) F}
    (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1) :
    (x : Matrix (Fin 2) (Fin 2) F) ^ 2 + (x : Matrix (Fin 2) (Fin 2) F) + 1 = 0 := by
  have hM3 : (x : Matrix (Fin 2) (Fin 2) F) ^ 3 = 1 := by
    have := congrArg (fun y : Matrix.SpecialLinearGroup (Fin 2) F =>
      (y : Matrix (Fin 2) (Fin 2) F)) hx3
    simpa [Matrix.SpecialLinearGroup.coe_pow] using this
  have hdet : (x : Matrix (Fin 2) (Fin 2) F).det = 1 := x.2
  obtain ⟨a, b, c, d, hM⟩ : ∃ a b c d : F, (x : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  rw [hM] at hM3 hdet ⊢
  rw [Matrix.det_fin_two_of] at hdet
  have e00 := congrFun (congrFun hM3 0) 0
  have e01 := congrFun (congrFun hM3 0) 1
  have e10 := congrFun (congrFun hM3 1) 0
  have e11 := congrFun (congrFun hM3 1) 1
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hb : b * ((a + d) ^ 2 - 1) = 0 := by linear_combination e01 + b * hdet
  have hc : c * ((a + d) ^ 2 - 1) = 0 := by linear_combination e10 + c * hdet
  have ha : ((a + d) ^ 2 - 1) * a = 1 + (a + d) := by
    linear_combination e00 + (2 * a + d) * hdet
  have hd : ((a + d) ^ 2 - 1) * d = 1 + (a + d) := by
    linear_combination e11 + (a + 2 * d) * hdet
  by_cases ht : a + d + 1 = 0
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two]
    · linear_combination a * ht - hdet
    · linear_combination b * ht
    · linear_combination c * ht
    · linear_combination d * ht - hdet
  · exfalso
    have hsq : (a + d) ^ 2 - 1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha
      exact ht (by linear_combination -ha)
    have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hsq
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hsq
    have h1a : (a + d - 1) * a = 1 := by
      apply mul_left_cancel₀ ht
      linear_combination ha
    have h1d : (a + d - 1) * d = 1 := by
      apply mul_left_cancel₀ ht
      linear_combination hd
    have had : a = d := by
      have : (a + d - 1) * (a - d) = 0 := by linear_combination h1a - h1d
      have hne : a + d - 1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1a
        exact zero_ne_one h1a
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
    subst had
    subst hb0
    subst hc0
    have ha2 : a * a = 1 := by linear_combination hdet
    have ha3 : a * a * a = 1 := by linear_combination e00
    have ha1 : a = 1 := by linear_combination ha3 - a * ha2
    subst ha1
    apply hx1
    apply Subtype.ext
    rw [hM, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]

open scoped MatrixGroups in
open Subgroup in
theorem sq_eq_one_of_mem_center {k : Type} [Field k] {x : SL(2, k)}
    (hx : x ∈ Subgroup.center SL(2, k)) : x ^ 2 = 1 := by
  obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hrx, ← map_pow, hr, map_one]
  rfl

open scoped MatrixGroups in
open Matrix in
theorem sq_eq_one_of_mem_center_sl2 {F : Type*} [CommRing F] {x : SL(2, F)}
    (hx : x ∈ Subgroup.center SL(2, F)) : x ^ 2 = 1 := by
  obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hrx, ← map_pow, hr, map_one]
  rfl

theorem sq_eq_one_of_pow_four_eq_one {K : Type} [Field K] [CharP K 2]
    (A : Matrix.SpecialLinearGroup (Fin 2) K) (h : A ^ 4 = 1) : A ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M : Matrix (Fin 2) (Fin 2) K := (A : Matrix (Fin 2) (Fin 2) K) with hMdef
  have hM4 : M ^ 4 = 1 := by
    have := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) K =>
      (B : Matrix (Fin 2) (Fin 2) K)) h
    simpa [hMdef] using this
  have hnil : IsNilpotent (M - 1) := by
    refine ⟨4, ?_⟩
    have := sub_pow_char_pow_of_commute (R := Matrix (Fin 2) (Fin 2) K) 2 2
      (Commute.one_right M)
    norm_num at this
    rw [this, hM4, sub_self]
  have htr : Matrix.trace (M - 1) = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have ht : M 0 0 + M 1 1 = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_fin_two] at htr
    simpa [h2] using htr
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := A.2
    rwa [Matrix.det_fin_two] at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMdef.symm, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * ht - hdet - h2
  · linear_combination M 0 1 * ht
  · linear_combination M 1 0 * ht
  · linear_combination M 1 1 * ht - hdet - h2

open scoped MatrixGroups in
theorem vc_sl3_invol : ∀ A : SL(2, ZMod 3), A * A = 1 → A ≠ 1 → A = -1 := by decide

section

open Matrix
variable {E : Type*} [Field E]

theorem coe_sl_mul (x y : SpecialLinearGroup (Fin 2) E) : (x * y).1 = x.1 * y.1 := rfl

end

section

open Matrix
variable {F : Type*} [Field F]

theorem T_comm {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (s t : F) :
    SpecialLinearGroup.transvection hij s * SpecialLinearGroup.transvection hjk t *
        (SpecialLinearGroup.transvection hij s)⁻¹ * (SpecialLinearGroup.transvection hjk t)⁻¹ =
      SpecialLinearGroup.transvection hik (s * t) := by
  rw [SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_inv]
  apply Subtype.ext
  change (SpecialLinearGroup.transvection hij s : Matrix (Fin n) (Fin n) F) *
      (SpecialLinearGroup.transvection hjk t : Matrix (Fin n) (Fin n) F) *
      (SpecialLinearGroup.transvection hij (-s) : Matrix (Fin n) (Fin n) F) *
      (SpecialLinearGroup.transvection hjk (-t) : Matrix (Fin n) (Fin n) F) =
      (SpecialLinearGroup.transvection hik (s * t) : Matrix (Fin n) (Fin n) F)
  simp only [SpecialLinearGroup.transvection_coe, mul_add, add_mul,
    mul_one, one_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hjk.symm,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hik.symm]
  simp only [zero_mul, add_zero, mul_neg, neg_mul, neg_neg, ← single_neg]
  abel

end

section

open Matrix
variable {F : Type} [Field F]

theorem SL_inv_coe (A : SpecialLinearGroup (Fin 2) F) :
    ((A⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      adjugate (A : Matrix (Fin 2) (Fin 2) F) := rfl

theorem inv_transvection {i j : Fin 3} (hij : i ≠ j) (b : F) :
    (Matrix.SpecialLinearGroup.transvection hij b)⁻¹ =
      Matrix.SpecialLinearGroup.transvection hij (-b) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  show Matrix.transvection i j b * Matrix.transvection i j (-b) = 1
  rw [transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero]

theorem slCoeMul (g h : SpecialLinearGroup (Fin 3) F) :
    ((g * h : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      (g : Matrix (Fin 3) (Fin 3) F) * (h : Matrix (Fin 3) (Fin 3) F) := rfl

theorem slTranspose_inv (g : SpecialLinearGroup (Fin 3) F) :
    SpecialLinearGroup.transpose g⁻¹ = (SpecialLinearGroup.transpose g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  show ((g⁻¹).val)ᵀ * (g.val)ᵀ = 1
  rw [← Matrix.transpose_mul,
    show g.val * (g⁻¹).val = 1 from congrArg Subtype.val (mul_inv_cancel g),
    Matrix.transpose_one]

theorem sl_mul_apply (g h : SpecialLinearGroup (Fin 2) F) (i j : Fin 2) :
    ((g * h : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
      (g : Matrix (Fin 2) (Fin 2) F) i 0 * (h : Matrix (Fin 2) (Fin 2) F) 0 j +
        (g : Matrix (Fin 2) (Fin 2) F) i 1 * (h : Matrix (Fin 2) (Fin 2) F) 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem transpose_transpose' (g : SpecialLinearGroup (Fin 3) F) :
    SpecialLinearGroup.transpose (SpecialLinearGroup.transpose g) = g :=
  Subtype.ext (Matrix.transpose_transpose g.val)

theorem upper_det {g : SpecialLinearGroup (Fin 2) F} (hg : (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
  have := g.2
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at this
  exact this

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

theorem exists_noncommuting_sl2 : ∃ s t : SpecialLinearGroup (Fin 2) F, s * t ≠ t * s := by
  refine ⟨SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1,
    SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) 1, fun h => ?_⟩
  have h1 := congrArg (fun A : SpecialLinearGroup (Fin 2) F => (A : Matrix (Fin 2) (Fin 2) F) 0 0) h
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h1
  simp [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single_apply, Matrix.one_apply] at h1

theorem sl2_symp (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    (A : Matrix (Fin 2) (Fin 2) F)ᵀ * !![0, 1; 1, 0] * (A : Matrix (Fin 2) (Fin 2) F) =
      !![0, 1; 1, 0] := by
  have hneg : !![(0 : F), 1; 1, 0] = !![0, 1; -1, 0] := by rw [CharTwo.neg_eq]
  have key : ∀ B : Matrix (Fin 2) (Fin 2) F,
      Bᵀ * !![0, 1; -1, 0] * B = B.det • !![0, 1; -1, 0] := by
    intro B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  rw [hneg, key, A.2, one_smul]

omit [CharP F 2] in
theorem sl2_two_trans (w₁ w₂ w₁' w₂' z₁ z₂ z₁' z₂' : F) (hΔ : w₁ * w₂' - w₂ * w₁' ≠ 0)
    (hΔz : z₁ * z₂' - z₂ * z₁' ≠ 0) :
    ∃ (N : Matrix.SpecialLinearGroup (Fin 2) F) (κ : F), κ ≠ 0 ∧
      N 0 0 * w₁ + N 0 1 * w₂ = z₁ ∧ N 1 0 * w₁ + N 1 1 * w₂ = z₂ ∧
      N 0 0 * w₁' + N 0 1 * w₂' = κ * z₁' ∧ N 1 0 * w₁' + N 1 1 * w₂' = κ * z₂' := by
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : F, Δ = w₁ * w₂' - w₂ * w₁' := ⟨_, rfl⟩
  obtain ⟨Δz, hΔzd⟩ : ∃ Δz : F, Δz = z₁ * z₂' - z₂ * z₁' := ⟨_, rfl⟩
  have hΔ' : Δ ≠ 0 := hΔd ▸ hΔ
  have hΔz' : Δz ≠ 0 := hΔzd ▸ hΔz
  obtain ⟨κ, hκ⟩ : ∃ κ : F, κ = Δ / Δz := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero hΔ' hΔz'
  have hdet : ((z₁ * w₂' - κ * z₁' * w₂) / Δ) * ((κ * z₂' * w₁ - z₂ * w₁') / Δ) -
      ((κ * z₁' * w₁ - z₁ * w₁') / Δ) * ((z₂ * w₂' - κ * z₂' * w₂) / Δ) = 1 := by
    rw [hκ]
    field_simp
    subst hΔd hΔzd
    ring
  refine ⟨⟨!![(z₁ * w₂' - κ * z₁' * w₂) / Δ, (κ * z₁' * w₁ - z₁ * w₁') / Δ;
      (z₂ * w₂' - κ * z₂' * w₂) / Δ, (κ * z₂' * w₁ - z₂ * w₁') / Δ], by
        rw [Matrix.det_fin_two_of]
        exact hdet⟩, κ, hκ0, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    subst hΔd
    ring

end

section

open Matrix
variable {F : Type} [Field F] [Finite F]

theorem card_SL_three :
    Nat.card (SpecialLinearGroup (Fin 3) F) =
      Nat.card F ^ 3 * ((Nat.card F ^ 2 - 1) * (Nat.card F ^ 3 - 1)) := by
  have := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_three, Nat.card_eq_fintype_card]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  set q := Fintype.card F
  have h1 : 1 ≤ q := by omega
  have h2 : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) q
  have h3 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h5 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e : (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) =
      (q - 1) * (q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1))) := by
    zify [h1, h2, h3, h4, h5]
    ring
  rw [e, Nat.mul_div_cancel_left _ (by omega)]

end

section

open Matrix
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] [CharP F 2] in
theorem pow_entries_of_lower_eq_zero {h : SpecialLinearGroup (Fin 2) F}
    (hγ : (h : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (k : ℕ) :
    ((h ^ k : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      ((h ^ k : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (h : Matrix (Fin 2) (Fin 2) F) 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    show ((h ^ k).1 * h.1) 1 0 = 0 ∧ ((h ^ k).1 * h.1) 0 0 = h.1 0 0 ^ (k + 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have hγ' : h.1 1 0 = 0 := hγ
    rw [ih.1, ih.2, hγ']
    constructor <;> ring

end

section

open Matrix
variable {F : Type} [Field F] {n : ℕ}

theorem smul_vec_eq (x : SpecialLinearGroup (Fin n) F) (v : Fin n → F) :
    x • v = (x : Matrix (Fin n) (Fin n) F) *ᵥ v :=
  Matrix.smul_eq_mulVec _ _

theorem tv_apply_ne {i j : Fin n} (h : i ≠ j) (x : F) :
    ((SpecialLinearGroup.transvection h x : SpecialLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) i j = x := by
  show (Matrix.transvection i j x) i j = x
  simp [Matrix.transvection, h]

end

section

open Matrix
variable {K : Type*} [Field K]

theorem SL_mulVec_ne_zero (X : SpecialLinearGroup (Fin 2) K) {v : Fin 2 → K} (hv : v ≠ 0) :
    (X : Matrix (Fin 2) (Fin 2) K) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have : ((X⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *ᵥ
      ((X : Matrix (Fin 2) (Fin 2) K) *ᵥ v) = 0 := by rw [h, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at this

end

section

open Matrix
variable {K : Type*} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem sl_mulVec_inv_mulVec {n : ℕ} (g : SpecialLinearGroup (Fin n) K) (w : Fin n → K) :
    (g : Matrix (Fin n) (Fin n) K) *ᵥ (((g⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

end

section

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem coe_inv_eq_of_mul_eq_one {g : SpecialLinearGroup (Fin n) K}
    {B : Matrix (Fin n) (Fin n) K} (h : (g : Matrix (Fin n) (Fin n) K) * B = 1) :
    ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = B := by
  have h1 : ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  calc ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((g : Matrix (Fin n) (Fin n) K) * B) := by rw [h, Matrix.mul_one]
    _ = B := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

end

section

open Matrix
variable {K : Type*} [Field K] {r : ℕ}

theorem coe_mul_coe_inv' (A : SpecialLinearGroup (Fin r) K) :
    (A : Matrix (Fin r) (Fin r) K) * ((A⁻¹ : SpecialLinearGroup (Fin r) K) :
      Matrix (Fin r) (Fin r) K) = 1 :=
  congrArg Subtype.val (mul_inv_cancel A)

end

section

open Matrix
variable {K : Type} [Field K]

theorem adjugate_coe (s : Matrix.SpecialLinearGroup (Fin 2) K) :
    (s : Matrix (Fin 2) (Fin 2) K).adjugate = ((s⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) :=
  (Matrix.SpecialLinearGroup.coe_inv s).symm

theorem isDiag_inv {M : SpecialLinearGroup (Fin 3) K}
    (h : (M : Matrix (Fin 3) (Fin 3) K).IsDiag) :
    ((M⁻¹ : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).IsDiag := by
  rw [Matrix.SpecialLinearGroup.coe_inv, ← h.diagonal_diag, adjugate_diagonal]
  exact isDiag_diagonal _

theorem map_entry (τ : K ≃+* K) (A : SpecialLinearGroup (Fin 3) K) (i j : Fin 3) :
    (SpecialLinearGroup.map τ.toRingHom A : Matrix (Fin 3) (Fin 3) K) i j =
      τ ((A : Matrix (Fin 3) (Fin 3) K) i j) := by
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  simp [Matrix.map_apply]

theorem mulVec_mulVec_SL (A B : SpecialLinearGroup (Fin 3) K) (v : Fin 3 → K) :
    (A : Matrix (Fin 3) (Fin 3) K) *ᵥ ((B : Matrix (Fin 3) (Fin 3) K) *ᵥ v) =
      ((A * B : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]

theorem slTransvection_eq_of_eq {n : ℕ} {i j i' j' : Fin n} (hij : i ≠ j) (h' : i' ≠ j')
    (hi : i = i') (hj : j = j') {c c' : K} (hc : c = c') :
    SpecialLinearGroup.transvection hij c = SpecialLinearGroup.transvection h' c' := by
  subst hi hj hc
  rfl

end

section

open Matrix
variable {n : ℕ} {K : Type*} [Field K]

theorem coe_mul_specialLinear (a b : SpecialLinearGroup (Fin n) K) :
    ((a * b : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (a : Matrix (Fin n) (Fin n) K) * (b : Matrix (Fin n) (Fin n) K) := rfl

theorem coe_one_specialLinear : ((1 : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := rfl

theorem inv_mulVec_mulVec' (g : SpecialLinearGroup (Fin n) K) (w : Fin n → K) :
    ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ w) = w := by
  rw [mulVec_mulVec]
  have e : ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 := by
    change ((g⁻¹ * g : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    rw [inv_mul_cancel]
    rfl
  rw [e, one_mulVec]

theorem mulVec_inv_mulVec' (g : SpecialLinearGroup (Fin n) K) (w : Fin n → K) :
    (g : Matrix (Fin n) (Fin n) K) *ᵥ
      (((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w) = w := by
  rw [mulVec_mulVec]
  have e : (g : Matrix (Fin n) (Fin n) K) *
      ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    change ((g * g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    rw [mul_inv_cancel]
    rfl
  rw [e, one_mulVec]

end

section

open Module QuadraticMap Subgroup
variable {K : Type*} [Field K]

theorem specialLinear_two_eq_one_or_neg_one (h2 : (2 : K) ≠ 0)
    {A : Matrix.SpecialLinearGroup (Fin 2) K} (hA : A ^ 2 = 1) : A = 1 ∨ A = -1 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.2
  rw [Matrix.det_fin_two] at hdet
  have hm : (A : Matrix (Fin 2) (Fin 2) K) * A = 1 := by
    have h := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) K =>
      (B : Matrix (Fin 2) (Fin 2) K)) hA
    simpa [_root_.sq] using h
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at e00 e11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by
    decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e01 e10
  have hs : A 0 0 + A 1 1 ≠ 0 := by
    intro hs
    apply h2
    linear_combination -(e00 + hdet) + A 0 0 * hs
  have hb : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right hs
  have hc : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right hs
  have ha : A 0 0 * A 0 0 = 1 := by rw [hb, zero_mul, add_zero] at e00; exact e00
  have hd : A 1 1 = A 0 0 := by
    have had : A 0 0 * A 1 1 = 1 := by rw [hb, zero_mul, sub_zero] at hdet; exact hdet
    have h0 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one ha
    exact mul_left_cancel₀ h0 (had.trans ha.symm)
  have hsq : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination ha
  rcases mul_eq_zero.mp hsq with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd] <;> linear_combination h
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd] <;> linear_combination h

end

section

open Subgroup
variable {F : Type*} [Field F] [CharP F 2]

theorem sq_eq_trace_smul_add_one (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    (g : Matrix (Fin 2) (Fin 2) F) * g =
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0 + (g : Matrix (Fin 2) (Fin 2) F) 1 1) • g + 1 := by
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    simp <;> first | ring1 | linear_combination (-1 : F) * hdet - h2

end

section

open scoped LinearAlgebra.Projectivization
open Matrix Module
variable {k : Type*} [Field k]

theorem exists_smul_e0 {w : Fin 2 → k} (hw : w ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin 2) k, g • (Pi.single 0 1 : Fin 2 → k) = w := by
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1; apply hw; funext i; fin_cases i <;> simp [h0, h1]
    obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 2) k,
        (g : Matrix (Fin 2) (Fin 2) k) = !![0, -(w 1)⁻¹; w 1, 0] :=
      ⟨⟨_, by simp [Matrix.det_fin_two, h1]⟩, rfl⟩
    refine ⟨g, ?_⟩
    rw [Matrix.SpecialLinearGroup.smul_def, hg]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 2) k,
        (g : Matrix (Fin 2) (Fin 2) k) = !![w 0, 0; w 1, (w 0)⁻¹] :=
      ⟨⟨_, by simp [Matrix.det_fin_two, h0]⟩, rfl⟩
    refine ⟨g, ?_⟩
    rw [Matrix.SpecialLinearGroup.smul_def, hg]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end

section

open scoped Matrix
variable {F : Type*} [Field F]

theorem diag_mul_diag {D : Matrix.SpecialLinearGroup (Fin 2) F}
    (hD : (D : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (D : Matrix (Fin 2) (Fin 2) F) 0 0 * (D : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
  have hdet := D.2
  rw [Matrix.det_fin_two, hD] at hdet
  simpa using hdet

end

section

open scoped Matrix MatrixGroups
variable {F : Type} [Field F]

theorem neg_one_comm (A : SL(2, F)) : (-1 : SL(2, F)) * A = A * (-1) := by
  apply Subtype.ext
  simp

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type*} [Field F]

theorem not_mem_center_of_apply_zero_one_ne_zero {A : SL(2, F)}
    (h : (A : Matrix (Fin 2) (Fin 2) F) 0 1 ≠ 0) : A ∉ Subgroup.center SL(2, F) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  rintro ⟨r, -, hr⟩
  apply h
  rw [← hr]
  simp

theorem schur_vec (φ : (Fin 2 → F) → (Fin 2 → F)) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hequiv : ∀ (s : SL(2, F)) (x : Fin 2 → F),
      φ ((s : Matrix (Fin 2) (Fin 2) F).mulVec x) = (s : Matrix (Fin 2) (Fin 2) F).mulVec (φ x)) :
    ∃ c : F, ∀ x, φ x = c • x := by
  have h0 : φ 0 = 0 := by simpa using hadd 0 0
  obtain ⟨c, hc⟩ : ∃ c : F, φ ![1, 0] = c • ![1, 0] := by
    refine ⟨φ ![1, 0] 0, ?_⟩
    have h := hequiv ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ ![1, 0]
    have hu : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F).mulVec ![1, 0] = ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [hu] at h
    have h1 : φ ![1, 0] 1 = 0 := by
      have := congrFun h 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      exact this
    ext i; fin_cases i
    · simp
    · simpa using h1
  have htrans : ∀ x : Fin 2 → F, x ≠ 0 →
      ∃ s : SL(2, F), (s : Matrix (Fin 2) (Fin 2) F).mulVec ![1, 0] = x := by
    intro x hx
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1; apply hx; ext i; fin_cases i <;> simp [h0, h1]
      refine ⟨⟨!![0, -(x 1)⁻¹; x 1, 0], ?_⟩, ?_⟩
      · simp [Matrix.det_fin_two, h1]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
    · refine ⟨⟨!![x 0, 0; x 1, (x 0)⁻¹], ?_⟩, ?_⟩
      · simp [Matrix.det_fin_two, h0]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨c, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [h0]
  · obtain ⟨s, hs⟩ := htrans x hx
    rw [← hs, hequiv s, hc, Matrix.mulVec_smul]

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type*} [Field F] [CharP F 2]

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F]

theorem coe_inv_sl (A : SL(2, F)) :
    ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      !![(A : Matrix (Fin 2) (Fin 2) F) 1 1, -(A : Matrix (Fin 2) (Fin 2) F) 0 1;
        -(A : Matrix (Fin 2) (Fin 2) F) 1 0, (A : Matrix (Fin 2) (Fin 2) F) 0 0] := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem diag_mul_eq_one {g : SL(3, F)} (h10 : (g : Matrix (Fin 3) (Fin 3) F) 1 0 = 0)
    (h20 : (g : Matrix (Fin 3) (Fin 3) F) 2 0 = 0) (h21 : (g : Matrix (Fin 3) (Fin 3) F) 2 1 = 0) :
    (g : Matrix (Fin 3) (Fin 3) F) 0 0 * (g : Matrix (Fin 3) (Fin 3) F) 1 1 *
      (g : Matrix (Fin 3) (Fin 3) F) 2 2 = 1 := by
  have h := g.2
  rw [det_fin_three, h10, h20, h21] at h
  simpa using h

omit [CharP F 2] in
theorem eq_one_of_mulVec {g : SL(3, F)} (h : ∀ v, (g : Matrix (Fin 3) (Fin 3) F) *ᵥ v = v) :
    g = 1 := by
  apply Subtype.ext
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this

omit [CharP F 2] in
theorem slCoeInvMul (g : SL(3, F)) :
    ((g⁻¹ : SL(3, F)) : Matrix (Fin 3) (Fin 3) F) * (g : Matrix (Fin 3) (Fin 3) F) = 1 :=
  congrArg (fun x : SL(3, F) => (x : Matrix (Fin 3) (Fin 3) F)) (inv_mul_cancel g)

omit [CharP F 2] in
theorem slCoeMulInv (g : SL(3, F)) :
    (g : Matrix (Fin 3) (Fin 3) F) * ((g⁻¹ : SL(3, F)) : Matrix (Fin 3) (Fin 3) F) = 1 :=
  congrArg (fun x : SL(3, F) => (x : Matrix (Fin 3) (Fin 3) F)) (mul_inv_cancel g)

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type*} [Field K]

theorem entries_det (g : SL(2, K)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

set_option linter.unusedSectionVars false in
theorem ext_entries {g h : SL(2,K)} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1)
    (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

theorem center_offDiag {N : SL(2, K)}
    (hN : N ∈ Subgroup.center SL(2, K)) : (N : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  obtain ⟨c, -, hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hN
  rw [← hc]
  simp

theorem coe_neg_one_sl2 : ((-1 : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = -1 := rfl

theorem exists_SL_mulVec_single_eq {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ m : SL(2, K), (m : Matrix (Fin 2) (Fin 2) K) *ᵥ Pi.single 0 1 = v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [det_fin_two_of, h1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [det_fin_two_of, h0]⟩, ?_⟩
    ext i
    fin_cases i <;> simp

theorem exists_smul_one_of_commute_sl (M : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ g : SL(2, K), M * (g : Matrix (Fin 2) (Fin 2) K) = (g : Matrix (Fin 2) (Fin 2) K) * M) :
    ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  let g1 : SL(2, K) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let g2 : SL(2, K) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have e1 := h g1
  have e2 := h g2
  have e10 := congrFun (congrFun e1 0) 0
  have e11 := congrFun (congrFun e1 0) 1
  have e20 := congrFun (congrFun e2 0) 0
  simp [g1, g2, Matrix.mul_apply, Fin.sum_univ_two] at e10 e11 e20
  refine ⟨M 0 0, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> first | assumption | linear_combination (-1 : K) * e11

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K] [CharP K 2]

theorem transvection_one_mul_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    SpecialLinearGroup.transvection hab (1 : K) * SpecialLinearGroup.transvection hab 1 = 1 := by
  apply Subtype.ext
  change Matrix.transvection a b (1 : K) * Matrix.transvection a b 1 = 1
  rw [Matrix.transvection_mul_transvection_same a b hab (1 : K) 1, CharTwo.add_self_eq_zero,
    Matrix.transvection_zero]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem sl_coe_inv_mul (g : SpecialLinearGroup (Fin n) K) :
    ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

end

section

open scoped MatrixGroups
open Matrix
variable {L : Type} [Field L] [IsAlgClosed L]

omit [IsAlgClosed L] in
theorem rcl_map_transvection {k : Type} [Field k] [Algebra k L] {i j : Fin 3}
    (hij : i ≠ j) (t : k) :
    Matrix.SpecialLinearGroup.map (algebraMap k L) (Matrix.SpecialLinearGroup.transvection hij t) =
      Matrix.SpecialLinearGroup.transvection hij (algebraMap k L t) :=
  Matrix.SpecialLinearGroup.map_transvection (algebraMap k L) hij t

end

section

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup
variable {F : Type*} [Field F]

theorem apply_zero_zero_mul (g h : SL(2, F)) : (g * h) 0 0 = g 0 0 * h 0 0 + g 0 1 * h 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem inv_lower_left (g : SL(2, F)) : (g⁻¹) 1 0 = -g 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem sl2_inv_00 (g : SL(2, F)) : (g⁻¹) 0 0 = g 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem sl2_inv_01 (g : SL(2, F)) : (g⁻¹) 0 1 = -g 0 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem sl2_inv_11 (g : SL(2, F)) : (g⁻¹) 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem sl2_mul_01 (g h : SL(2, F)) : (g * h) 0 1 = g 0 0 * h 0 1 + g 0 1 * h 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_mul_10 (g h : SL(2, F)) : (g * h) 1 0 = g 1 0 * h 0 0 + g 1 1 * h 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_mul_11 (g h : SL(2, F)) : (g * h) 1 1 = g 1 0 * h 0 1 + g 1 1 * h 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

end

section

open scoped MatrixGroups
open Subgroup
variable {F : Type} [Field F]

theorem exists_eq_scalar_of_mem_center {A : SL(2, F)} (hA : A ∈ center SL(2, F)) :
    ∃ r : F, r ^ 2 = 1 ∧ (A : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) r := by
  obtain ⟨r, hr, hA'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  exact ⟨r, by simpa using hr, hA'.symm⟩

end

section

open scoped MatrixGroups
open Subgroup
variable {k : Type} [Field k]

theorem neg_one_mem_center : (-1 : SL(2, k)) ∈ center SL(2, k) := by
  rw [mem_center_iff]
  intro g
  ext i j
  simp

end

section

open scoped MatrixGroups
variable {F : Type} [Field F]

theorem det_two (g : SL(2, F)) :
    (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
  have h := g.2
  rwa [Matrix.det_fin_two] at h

theorem eq_one_of_mem_center_sl2 [CharP F 2] {z : SL(2, F)}
    (hz : z ∈ Subgroup.center SL(2, F)) : z = 1 := by
  obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  rw [Fintype.card_fin] at hr
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hr1 : r = 1 := by
    have : (r - 1) * (r - 1) = 0 := by linear_combination hr - (r - 1) * h2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp this)
  ext i j
  rw [← hrz, hr1]
  simp

theorem upper_mul {x y : SL(2, F)} (hx : (x : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hy : (y : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ((x * y : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      ((x * y : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (x : Matrix (Fin 2) (Fin 2) F) 0 0 * (y : Matrix (Fin 2) (Fin 2) F) 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  constructor <;> ring

end

section

open scoped MatrixGroups
variable {K : Type*} [Field K] [CharP K 2]

theorem sl2_equal_diagonal_inv (B : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : B 0 0 = B 1 1) : B⁻¹ = B := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CharTwo.neg_eq, h]

end

section

open scoped MatrixGroups
variable {K : Type} {L : Type} [Field K] [Field L] [Algebra K L]

omit [Algebra K L] in
theorem sl2_map_injective (f : K →+* L) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  intro A B h
  ext i j
  have := congrFun (congrFun (congrArg (fun C : SL(2, L) => (C : Matrix (Fin 2) (Fin 2) L)) h) i) j
  simpa using f.injective this

end

section

open scoped MatrixGroups
variable {k : Type} [Field k] [CharP k 2]

omit [CharP k 2] in
theorem inv_lower_zero_of_upper {g : SL(2, k)} (hg : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    ((g⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [hg]

end

section

open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement
variable {F : Type*} [Field F]

theorem sl_mulVec_inv (h : SL(2, F)) (v : Fin 2 → F) :
    ((h⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).mulVec
      ((h : Matrix (Fin 2) (Fin 2) F).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem sl_mulVec_inv' (h : SL(2, F)) (v : Fin 2 → F) :
    (h : Matrix (Fin 2) (Fin 2) F).mulVec
      (((h⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

end

section

open scoped MatrixGroups Matrix
variable {F : Type} [Field F]

end

section

open scoped MatrixGroups Pointwise
open Matrix
variable {K : Type*} [Field K]

theorem sl_eq {x y : SL(2, K)}
    (h : (x : Matrix (Fin 2) (Fin 2) K) = (y : Matrix (Fin 2) (Fin 2) K)) : x = y :=
  Subtype.ext h

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {F : Type*} [Field F] [Finite F]

theorem card_specialLinear_two : Nat.card SL(2, F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  have : Fintype F := Fintype.ofFinite F
  rw [Matrix.card_SL_field 2, Nat.card_eq_fintype_card]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  have h1 : q ^ 2 - q = q * (q - 1) := by
    rw [Nat.mul_sub, mul_one, pow_two]
  rw [h1]
  exact Nat.div_eq_of_eq_mul_left (by omega) (by ring)

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem coe_inv_mul_self (g : SL(4, F)) :
    ((g⁻¹ : SL(4, F)) : Matrix (Fin 4) (Fin 4) F) * (g : Matrix (Fin 4) (Fin 4) F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem coe_mul_inv_self (g : SL(4, F)) :
    (g : Matrix (Fin 4) (Fin 4) F) * ((g⁻¹ : SL(4, F)) : Matrix (Fin 4) (Fin 4) F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {K : Type} [Field K] [CharP K 2]

theorem mul_self_eq_add (X : SL(2, K)) :
    (X : Matrix (Fin 2) (Fin 2) K) * X = (X 0 0 + X 1 1) • (X : Matrix (Fin 2) (Fin 2) K) + 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hdet := X.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -hdet - h2

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem neg_one_sq_sl2 : (-1 : SL(2, K)) ^ 2 = 1 := by simp

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {K : Type} [Field K] {n : ℕ} {i : Fin n} {j : Fin n}

theorem transvection_inv_eq (hij : i ≠ j) (t : K) :
    (SpecialLinearGroup.transvection hij t)⁻¹ = SpecialLinearGroup.transvection hij (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← SpecialLinearGroup.transvection_add, add_neg_cancel,
    SpecialLinearGroup.transvection_coeff_zero]

end

section

open scoped MatrixGroups commutatorElement
open Subgroup Matrix
variable {K : Type} [Field K] [Finite K]

end

section

open scoped Pointwise MatrixGroups
open Matrix
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem sl_mulVec_ne_zero (A : SL(2, K)) {p : Fin 2 → K} (hp : p ≠ 0) :
    (A : Matrix (Fin 2) (Fin 2) K) *ᵥ p ≠ 0 := by
  intro h
  apply hp
  have h2 : ((A⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) *ᵥ
      ((A : Matrix (Fin 2) (Fin 2) K) *ᵥ p) = p := by
    rw [mulVec_mulVec]
    simp [adjugate_mul, A.2]
  rw [← h2, h, mulVec_zero]

end

section

open scoped Pointwise MatrixGroups
open Subgroup
variable {F : Type} [Field F]

theorem map_conj_one_inv (H : Subgroup SL(3, F)) :
    H.map (MulAut.conj (1 : SL(3, F))⁻¹).toMonoidHom = H := by
  ext x
  simp

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem coe_inv_eq {x : SpecialLinearGroup (Fin 4) F} {M : Matrix (Fin 4) (Fin 4) F}
    (h : (x : Matrix (Fin 4) (Fin 4) F) * M = 1) :
    ((x⁻¹ : SpecialLinearGroup (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) = M := by
  have h1 : ((x⁻¹ : SpecialLinearGroup (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * x = 1 :=
    congrArg (fun y : SpecialLinearGroup (Fin 4) F => (y : Matrix (Fin 4) (Fin 4) F))
      (inv_mul_cancel x)
  calc ((x⁻¹ : SpecialLinearGroup (Fin 4) F) : Matrix (Fin 4) (Fin 4) F)
      = ((x⁻¹ : SpecialLinearGroup (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (x * M) := by
        rw [h, Matrix.mul_one]
    _ = (((x⁻¹ : SpecialLinearGroup (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * x) * M :=
        (Matrix.mul_assoc _ _ _).symm
    _ = M := by rw [h1, Matrix.one_mul]

theorem neg_one_ne_one_sl2 (h2 : (2 : F) ≠ 0) : (-1 : SpecialLinearGroup (Fin 2) F) ≠ 1 := by
  intro h
  have := congrArg (fun g : SpecialLinearGroup (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp at this
  apply h2
  linear_combination -this

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem exists_SL_mulVec {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ A : SpecialLinearGroup (Fin 3) K,
      (A : Matrix (Fin 3) (Fin 3) K) *ᵥ (Pi.single 0 1 : Fin 3 → K) = v := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        funext i
        fin_cases i <;> simp [h0, h1, h2]
      refine ⟨⟨!![0, 1, 0; 0, 0, (v 2)⁻¹; v 2, 0, 0], by simp [Matrix.det_fin_three, h2]⟩, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1]
    · refine ⟨⟨!![0, -(v 1)⁻¹, 0; v 1, 0, 0; v 2, 0, 1], by simp [Matrix.det_fin_three, h1]⟩, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0]
  · refine ⟨⟨!![v 0, 0, 0; v 1, (v 0)⁻¹, 0; v 2, 0, 1], by simp [Matrix.det_fin_three, h0]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem inv_mulVec_mulVec_sl {n : ℕ} (s : SpecialLinearGroup (Fin n) K) (f : Fin n → K) :
    ((s⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      ((s : Matrix (Fin n) (Fin n) K) *ᵥ f) = f := by
  rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mulVec]

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem sl2_invol (h2 : (2 : F) ≠ 0) (A : Matrix.SpecialLinearGroup (Fin 2) F) (hA : A * A = 1) :
    A = 1 ∨ A = -1 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 1 := A.2
  rw [Matrix.det_fin_two] at hdet
  have e : ∀ i j, ((A * A : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
      ((1 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j := by
    intro i j; rw [hA]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  by_cases hs : a + d = 0
  · exfalso
    have hd : d = -a := by linear_combination hs
    apply h2
    rw [hd] at hdet
    linear_combination -(e00 + hdet)
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right hs
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right hs
    have ha2 : a * a = 1 := by rw [hb] at e00; linear_combination e00
    have had : a * d = 1 := by rw [hb, hc] at hdet; linear_combination hdet
    have hda : d = a := by linear_combination a * had - d * ha2
    have ha : a = 1 ∨ a = -1 := by
      have : (a - 1) * (a + 1) = 0 := by linear_combination ha2
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases ha with ha | ha
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc, hda, ha] at *
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc, hda, ha] at *

end

section

open scoped commutatorElement Matrix MatrixGroups
variable {K : Type} [Field K]

theorem coe_inv_mul_SL (a : SL(2, K)) :
    ((a⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem coe_mul_inv_SL (a : SL(2, K)) :
    (a : Matrix (Fin 2) (Fin 2) K) * ((a⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

end

section

variable (K : Type*) [Field K]

theorem card_center_SL_two_le :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) ≤ 2 := by
  rw [Nat.card_congr
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (i := (0 : Fin 2)) (R := K)).toEquiv]
  exact card_rootsOfUnity K 2

end

section

variable {K : Type*} [Field K]

theorem exists_sl_column (x : Fin 2 → K) (hx : x ≠ 0) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) K,
      (A : Matrix (Fin 2) (Fin 2) K).mulVec ![1, 0] = x := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      funext i
      fin_cases i <;> simp_all
    refine ⟨⟨!![0, -(x 1)⁻¹; x 1, 0], ?_⟩, ?_⟩
    · simp [Matrix.det_fin_two, h1]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![x 0, 0; x 1, (x 0)⁻¹], ?_⟩, ?_⟩
    · simp [Matrix.det_fin_two, h0]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end

section

universe u

theorem SL2_coe_eq_neg_one_of_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin 2) K) (hA : A ^ 2 = 1) (hA1 : A ≠ 1) :
    (A : Matrix (Fin 2) (Fin 2) K) = -1 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.2
  have hsq : (A : Matrix (Fin 2) (Fin 2) K) * A = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← sq, hA, Matrix.SpecialLinearGroup.coe_one]
  have e00 := congrFun (congrFun hsq 0) 0
  have e01 := congrFun (congrFun hsq 0) 1
  have e10 := congrFun (congrFun hsq 1) 0
  have e11 := congrFun (congrFun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hdet
  have htr : A 0 0 + A 1 1 ≠ 0 := by
    intro h0
    apply h2
    linear_combination -e00 - hdet + A 0 0 * h0
  have hβ : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right htr
  have hγ : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right htr
  rw [hβ, hγ] at hdet e00 e11
  have hαδ : A 0 0 = A 1 1 := by
    have h1 : A 0 0 * (A 0 0 - A 1 1) = 0 := by linear_combination e00 - hdet
    have hα0 : A 0 0 ≠ 0 := by
      intro h
      rw [h] at e00
      simp at e00
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα0)
  have hα : A 0 0 = 1 ∨ A 0 0 = -1 := by
    have : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination e00
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hα with h1 | h1
  · exfalso
    apply hA1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, hβ, hγ, ← hαδ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, hβ, hγ, ← hαδ]

theorem card_center_sl2_le {F : Type*} [Field F] [Finite F] :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) ≤ 2 := by
  classical
  have hsc : ∀ A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F),
      (A : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) ((A : Matrix (Fin 2) (Fin 2) F) 0 0) ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
    intro A hA
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    have h00 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = r := by
      rw [← hrA]; simp
    rw [h00]
    refine ⟨hrA.symm, ?_⟩
    rw [Fintype.card_fin, pow_two] at hr
    exact hr
  let g : ↥(Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) → Bool :=
    fun A => decide (((A : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1)
  have hg : Function.Injective g := by
    intro A B hAB
    obtain ⟨hA, hA2⟩ := hsc A A.2
    obtain ⟨hB, hB2⟩ := hsc B B.2
    have hAv := mul_self_eq_one_iff.mp hA2
    have hBv := mul_self_eq_one_iff.mp hB2
    have hAB' : ((A : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ↔
        ((B : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
      simpa [g] using hAB
    have h00 : ((A : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        ((B : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 := by
      by_cases ha1 : ((A : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
      · rw [ha1, hAB'.mp ha1]
      · have hb1 : ((B : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 1 :=
          fun hb => ha1 (hAB'.mpr hb)
        rw [hAv.resolve_left ha1, hBv.resolve_left hb1]
    apply Subtype.ext
    apply Subtype.ext
    rw [hA, hB, h00]
  calc Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) ≤ Nat.card Bool :=
        Nat.card_le_card_of_injective g hg
    _ = 2 := by simp

open Matrix in
theorem card_sl45_two {m : ℕ} (hm : m = 4 ∨ m = 5) :
    Nat.card (SpecialLinearGroup (Fin m) (ZMod 2)) = 20160 ∨
      Nat.card (SpecialLinearGroup (Fin m) (ZMod 2)) = 9999360 := by
  rcases hm with rfl | rfl
  · left
    rw [Matrix.card_SL_field]
    simp [Fin.prod_univ_four, ZMod.card]
  · right
    rw [Matrix.card_SL_field]
    simp [Fin.prod_univ_five, ZMod.card]

theorem center_specialLinear_eq_bot_of_card_four {K : Type} [Field K] [Fintype K]
    (hK : Fintype.card K = 4) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) K) = ⊥ := by
  classical
  rw [Subgroup.eq_bot_iff_forall]
  intro A hA
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : (4 : ℕ) ≠ 0)] at hr
    exact zero_ne_one hr
  have hr3 : r ^ 3 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one r hr0
    rwa [hK] at h
  have hr1 : r = 1 := by
    have h : r ^ 4 = r := by
      calc r ^ 4 = r ^ 3 * r := by ring
        _ = 1 * r := by rw [hr3]
        _ = r := one_mul r
    rw [hr] at h
    exact h.symm
  apply Subtype.ext
  rw [← hrA, hr1]
  simp

open scoped MatrixGroups in
open Matrix in
theorem coe_mul_neg_one {F : Type*} [Field F] (w : SL(2, F)) :
    ((w * (-1) : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = -(w : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, mul_neg, mul_one]

open scoped MatrixGroups commutatorElement in
theorem comm_fourth_central : ∀ q h : SL(2, ZMod 3), q ^ 4 = 1 → h ^ 4 = 1 →
    ⁅q, h⁆ = 1 ∨ ⁅q, h⁆ = -1 := by
  decide +kernel

theorem d3hom_card :
    Nat.card (DihedralGroup 3) = Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) := by
  rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card]
  decide +kernel

theorem diag2_pow_seven {K : Type} [Field K] {s : K} (hs : s ≠ 0) (hs7 : s ^ 7 = 1) :
    (Matrix.SpecialLinearGroup.diag2 s hs) ^ 7 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.diag2_coe, Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.pow_apply, hs7, inv_pow]

theorem diag2n_pow_eq_one {d : ℕ} {k : Type} [Field k] {i j : Fin d} (hij : i ≠ j)
    {a : k} (ha : a ≠ 0) {m : ℕ} (ham : a ^ m = 1) :
    Matrix.SpecialLinearGroup.diag2n hij a ha ^ m = 1 := by
  apply Subtype.ext
  ext r s
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.diagonal_pow, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
    Matrix.diagonal_apply, Pi.pow_apply]
  by_cases hrs : r = s
  · rw [ite_eq_left hrs, ite_eq_left hrs]
    by_cases hri : r = i
    · rw [ite_eq_left hri]
      exact ham
    · rw [ite_eq_right hri]
      by_cases hrj : r = j
      · rw [ite_eq_left hrj, inv_pow, ham, inv_one]
      · rw [ite_eq_right hrj, one_pow]
  · rw [ite_eq_right hrs, ite_eq_right hrs]

theorem eq_one_of_forall_smul_vec {k : Type*} [Field k] {g : Matrix.SpecialLinearGroup (Fin 2) k}
    (hall : ∀ w : Fin 2 → k, g • w = w) : g = 1 := by
  ext i j
  have := congrFun (hall (Pi.single j 1)) i
  rw [Matrix.SpecialLinearGroup.smul_def] at this
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using this

open Matrix in
theorem exists_pPart_diag_SL
    {d p : ℕ} {K : Type} [Field K] [Finite K]
    {L' : Type} [Group L'] {φ : SpecialLinearGroup (Fin d) K →* L'}
    (hp : p.Prime) (s0 : SpecialLinearGroup (Fin d) K)
    (hs0 : ∃ v : Fin d → K, (s0 : Matrix (Fin d) (Fin d) K) = diagonal v)
    {c : L'} (hc : φ s0 = c) (hcp : ∃ k : ℕ, c ^ p ^ k = 1) :
    ∃ s : SpecialLinearGroup (Fin d) K,
      (∃ v : Fin d → K, (s : Matrix (Fin d) (Fin d) K) = diagonal v) ∧
      (∃ k : ℕ, s ^ p ^ k = 1) ∧ φ s = c := by
  classical
  have : Finite (SpecialLinearGroup (Fin d) K) := by infer_instance
  obtain ⟨m, hm⟩ := hcp
  have hN : orderOf s0 ≠ 0 := (orderOf_pos s0).ne'
  obtain ⟨e, n', hn'p, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  have hcop : p.Coprime n' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hn'p
  have hc' : (p ^ m).Coprime n' := (hcop.symm.pow_right m).symm
  obtain ⟨t, ht⟩ := Nat.chineseRemainder hc' 1 0
  have ht1 : t ≡ 1 [MOD p ^ m] := ht.1
  have ht0 : t ≡ 0 [MOD n'] := ht.2
  refine ⟨s0 ^ t, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hs0
    exact ⟨v ^ t, by rw [Matrix.SpecialLinearGroup.coe_pow, hv, diagonal_pow]⟩
  · obtain ⟨q, hq⟩ := Nat.modEq_zero_iff_dvd.mp ht0
    refine ⟨e, ?_⟩
    have hNpow : s0 ^ (p ^ e * n') = 1 := by rw [← hN, pow_orderOf_eq_one]
    calc (s0 ^ t) ^ p ^ e = s0 ^ (t * p ^ e) := by rw [pow_mul]
      _ = s0 ^ (n' * q * p ^ e) := by rw [hq]
      _ = s0 ^ (q * (p ^ e * n')) := by congr 1; ring
      _ = (s0 ^ (p ^ e * n')) ^ q := by rw [← pow_mul]; congr 1; ring
      _ = 1 := by rw [hNpow, one_pow]
  · rw [map_pow, hc, pow_eq_pow_of_modEq ht1 hm, pow_one]

theorem exists_sl2_ne_one {p : ℕ} [Fact p.Prime] :
    ∃ y : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), y ≠ 1 := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, fun h => ?_⟩
  have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
  simp at this

theorem fixed_eq_zero {F : Type} [Field F] {w : Fin 3 → F}
    (hw : ∀ g : Matrix.SpecialLinearGroup (Fin 3) F, (g : Matrix (Fin 3) (Fin 3) F).mulVec w = w) :
    w = 0 := by
  funext j
  obtain ⟨i, hij⟩ : ∃ i : Fin 3, i ≠ j := ⟨j + 1, by
    intro h
    have := congrArg (fun x : Fin 3 => (x : ℕ)) h
    fin_cases j <;> simp_all⟩
  have h := congrFun (hw (Matrix.SpecialLinearGroup.transvection hij (1 : F))) i
  rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Matrix.single_mulVec] at h
  simpa using h

theorem gSLr_transvection_coe {m : ℕ} {F : Type} [Field F]
    {i j : Fin (m + 1)} (hij : i ≠ j) (b : F) :
    ((Matrix.SpecialLinearGroup.transvection hij b :
      Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      1 + b • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  rw [Matrix.SpecialLinearGroup.transvection_coe,
    show Matrix.single i j b = b • Matrix.single i j 1 by
      rw [Matrix.smul_single, smul_eq_mul, mul_one],
    Matrix.single_eq_single_vecMulVec_single]

open scoped commutatorElement in
open Matrix in
theorem hmbSM_hchain_mem {F : Type} [Field F] {m : ℕ}
    {T : Subgroup (SpecialLinearGroup (Fin (m + 1)) F)}
    {a b : SpecialLinearGroup (Fin (m + 1)) F} (ha : a ∈ T) (hb : b ∈ T) :
    ⁅a, b⁆ ∈ T := by
  rw [commutatorElement_def]
  exact T.mul_mem (T.mul_mem (T.mul_mem ha hb) (T.inv_mem ha)) (T.inv_mem hb)

open Subgroup Matrix in
theorem mem_center_SL_iff {F : Type} [Field F] (g : SpecialLinearGroup (Fin 2) F) :
    g ∈ center (SpecialLinearGroup (Fin 2) F) ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, hg⟩
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · left
      ext i j
      have := congrFun (congrFun hg i) j
      fin_cases i <;> fin_cases j <;> simpa using this.symm
    · right
      ext i j
      have := congrFun (congrFun hg i) j
      fin_cases i <;> fin_cases j <;> simpa using this.symm
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    · exact ⟨-1, by rw [neg_one_sq], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

open scoped MatrixGroups Matrix in
theorem natural_fixed {K : Type*} [Field K] {v : Fin 2 → K}
    (h : ∀ M : SL(2, K), (M : Matrix (Fin 2) (Fin 2) K) *ᵥ v = v) : v = 0 := by
  have h₁ := congrFun (h ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩) 0
  have h₂ := congrFun (h ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩) 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₁ h₂
  funext i
  fin_cases i
  · simpa using h₂
  · simpa using h₁

theorem nonempty_sl_equiv_of_ringEquiv {K L : Type} [Field K] [Field L] (e : K ≃+* L)
    (n : ℕ) : Nonempty (Matrix.SpecialLinearGroup (Fin n) K ≃*
      Matrix.SpecialLinearGroup (Fin n) L) :=
  ⟨{ toFun := Matrix.SpecialLinearGroup.map e.toRingHom
     invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
     left_inv := fun g => by ext i j; simp
     right_inv := fun g => by ext i j; simp
     map_mul' := map_mul _ }⟩

open scoped MatrixGroups in
theorem q3_conj : ∀ g a : SL(2, ZMod 3), a ^ 4 = 1 → (g * a * g⁻¹) ^ 4 = 1 := by
  decide +kernel

theorem rckM3as_map_injective {R S : Type*} [CommRing R] [CommRing S]
    {n : Type*} [Fintype n] [DecidableEq n] (σ : R ≃+* S) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := n) σ.toRingHom) := by
  intro A B h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply σ.injective
  have h' := congrFun (congrFun (congrArg
    (fun M : Matrix.SpecialLinearGroup n S => (M : Matrix n n S)) h) i) j
  simpa [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply] using h'

theorem rckM3as_map_surjective {R S : Type*} [CommRing R] [CommRing S]
    {n : Type*} [Fintype n] [DecidableEq n] (σ : R ≃+* S) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := n) σ.toRingHom) := by
  intro B
  refine ⟨⟨σ.symm.mapMatrix (B : Matrix n n S), ?_⟩, ?_⟩
  · rw [← RingEquiv.map_det σ.symm (B : Matrix n n S), B.2, map_one]
  · apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp only [RingEquiv.mapMatrix_apply]
    exact σ.apply_symm_apply _

open Matrix in
theorem sigSL_ext {n : ℕ} {R : Type*} [CommRing R] {A B : SpecialLinearGroup (Fin n) R}
    (h : (A : Matrix (Fin n) (Fin n) R) = (B : Matrix (Fin n) (Fin n) R)) : A = B :=
  Subtype.ext h

open scoped MatrixGroups commutatorElement in
theorem sl23_center_decide : ∀ g : SL(2, ZMod 3), (∀ y : SL(2, ZMod 3), y * g = g * y) →
    g = 1 ∨ g = -1 := by
  decide +kernel

open scoped MatrixGroups in
theorem sl23_center_sq : ∀ g : SL(2, ZMod 3), (∀ y : SL(2, ZMod 3), y * g = g * y) →
    g * g = 1 := by
  decide +kernel

theorem sl23_exists_noncomm : ∃ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    a * b ≠ b * a := by
  decide +kernel

open scoped MatrixGroups commutatorElement in
theorem sl23_one_ne_neg : (1 : SL(2, ZMod 3)) ≠ -1 := by decide

theorem sl2Three_exists_pow_four_ne : ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    g ^ 4 ≠ 1 := by
  decide +kernel

theorem sl2_closure_involutions_eq_top {F : Type} [Field F] [CharP F 2] :
    Subgroup.closure {g : Matrix.SpecialLinearGroup (Fin 2) F | g ^ 2 = 1} = ⊤ := by
  rw [eq_top_iff]
  rw [← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field
    (K := F) (ι := Fin 2)]
  refine Subgroup.closure_mono ?_
  rintro g ⟨t, rfl⟩
  obtain ⟨i, j, hij, c⟩ := t
  rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
  change (Matrix.SpecialLinearGroup.transvection hij c) ^ 2 = 1
  have h := Matrix.SpecialLinearGroup.transvection_add (F := F) hij c c
  rw [CharTwo.add_self_eq_zero, Matrix.SpecialLinearGroup.transvection_coeff_zero] at h
  rw [pow_two]
  exact h.symm

theorem sl2_eq_one_or_neg_one {F : Type*} [Field F] (hF : (2 : F) ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin 2) F) (h : A * A = 1) :
    (A : Matrix (Fin 2) (Fin 2) F) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) F) = -1 := by
  have hA := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) F =>
    (B : Matrix (Fin 2) (Fin 2) F)) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at hA
  have hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 1 := A.2
  have h00 := congrFun (congrFun hA 0) 0
  have h01 := congrFun (congrFun hA 0) 1
  have h10 := congrFun (congrFun hA 1) 0
  have h11 := congrFun (congrFun hA 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  rw [Matrix.det_fin_two] at hdet
  by_cases hs : (A : Matrix (Fin 2) (Fin 2) F) 0 0 + (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 0
  · exfalso
    apply hF
    linear_combination (-1 : F) * hdet - h00 + (A : Matrix (Fin 2) (Fin 2) F) 0 0 * hs
  · have hb : (A : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
      have : (A : Matrix (Fin 2) (Fin 2) F) 0 1 *
          ((A : Matrix (Fin 2) (Fin 2) F) 0 0 + (A : Matrix (Fin 2) (Fin 2) F) 1 1) = 0 := by
        linear_combination h01
      exact (mul_eq_zero.mp this).resolve_right hs
    have hc : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      have : (A : Matrix (Fin 2) (Fin 2) F) 1 0 *
          ((A : Matrix (Fin 2) (Fin 2) F) 0 0 + (A : Matrix (Fin 2) (Fin 2) F) 1 1) = 0 := by
        linear_combination h10
      exact (mul_eq_zero.mp this).resolve_right hs
    rw [hb, hc] at h00 h11 hdet
    have ha2 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
      linear_combination h00
    have had : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
      linear_combination hdet
    have ha0 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
      intro h0
      rw [h0] at ha2
      simp at ha2
    have hda : (A : Matrix (Fin 2) (Fin 2) F) 1 1 = (A : Matrix (Fin 2) (Fin 2) F) 0 0 :=
      (mul_left_cancel₀ ha0 (had.trans ha2.symm)).symm.symm
    rcases mul_self_eq_one_iff.mp ha2 with h1 | h1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, hda, hb, hc]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, hda, hb, hc]

theorem sl2_three_eq :
    ∀ x y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2),
      x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 → y = x ∨ y = x⁻¹ := by
  decide

theorem sl2_three_eq_of_mul_self {a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)}
    (ha : a * a = 1) (ha1 : a ≠ 1) (hb : b * b = 1) (hb1 : b ≠ 1) : a = b := by
  revert a b
  decide +kernel

open Matrix in
theorem sl3_center_card_le (K : Type) [Field K] :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin 3) K)) ≤ 3 := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity).toEquiv]
  have h : max (Fintype.card (Fin 3)) 1 = 3 := by simp
  rw [h]
  exact card_rootsOfUnity K 3

open scoped MatrixGroups in
theorem sl3_central_eq_one (g : SL(3, ZMod 2)) (hg : ∀ h : SL(3, ZMod 2), g * h = h * g) :
    g = 1 := by
  have hc : g ∈ Subgroup.center (SL(3, ZMod 2)) :=
    Subgroup.mem_center_iff.mpr (fun h => (hg h).symm)
  obtain ⟨r, hr, hgr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr1 : r = 1 := by
    have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases h01 r with h | h
    · exfalso
      rw [h, Fintype.card_fin, zero_pow (by norm_num)] at hr
      exact zero_ne_one hr
    · exact h
  apply Subtype.ext
  rw [← hgr, hr1]
  simp

theorem sl3_central_sq : ∀ M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    (∀ N : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), M * N = N * M) → M * M = 1 := by decide

open scoped MatrixGroups in
theorem sl3_three_factors :
    ∀ x : SL(2, ZMod 3), ∃ a b c : SL(2, ZMod 3),
      a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ c ^ 3 = 1 ∧ x = a * b * c := by
  decide +kernel

open scoped MatrixGroups in
theorem slMap_surjective_sp4 {K K' : Type} [Field K] [Field K'] (e : K ≃+* K') (m : ℕ) :
    Function.Surjective (Matrix.SpecialLinearGroup.map e.toRingHom : SL(m, K) →* SL(m, K')) := by
  intro b
  refine ⟨Matrix.SpecialLinearGroup.map e.symm.toRingHom b, ?_⟩
  apply Subtype.ext
  ext i j
  simp

theorem slTwo_central_eq_one_char_two {K : Type} [Field K] [CharP K 2]
    {g : Matrix.SpecialLinearGroup (Fin 2) K} (hg : ∀ h, h * g = g * h) : g = 1 := by
  obtain ⟨c, hc2, hcg⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.mp (Subgroup.mem_center_iff.mpr hg)
  rw [Fintype.card_fin] at hc2
  have hc1 : c = 1 := by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have h3 : (c - 1) ^ 2 = 0 := by linear_combination hc2 + (1 - c) * h2
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one, ← hcg, hc1, map_one]

lemma sp4e0_sl2_det {F : Type} [Field F] [CharP F 2]
    (m : Matrix.SpecialLinearGroup (Fin 2) F) :
    (m : Matrix (Fin 2) (Fin 2) F) 0 0 * (m : Matrix (Fin 2) (Fin 2) F) 1 1 +
      (m : Matrix (Fin 2) (Fin 2) F) 0 1 * (m : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h := m.2
  rw [Matrix.det_fin_two] at h
  linear_combination h + ((m : Matrix (Fin 2) (Fin 2) F) 0 1 *
    (m : Matrix (Fin 2) (Fin 2) F) 1 0) * h2

theorem specialLinearGroup_map_transvection' {K : Type} [Field K] (e : K ≃+* K)
    {i j : Fin 2} (hij : i ≠ j) (t : K) :
    Matrix.SpecialLinearGroup.map e.toRingHom (Matrix.SpecialLinearGroup.transvection hij t) =
      Matrix.SpecialLinearGroup.transvection hij (e t) := by
  classical
  ext a b
  by_cases h : i = a ∧ j = b <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply, h]

open scoped Pointwise in
open scoped LinearAlgebra.Projectivization in
theorem split_matrix_diag_or_antidiag
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F) (a b : Fˣ) (r : F)
    (ha_ne_inv : (a : F) ≠ (a⁻¹ : F))
    (heq :
      !![(b : F), 0; 0, (b⁻¹ : F)] * Matrix.scalar (Fin 2) r *
          (A : Matrix (Fin 2) (Fin 2) F) =
        (A : Matrix (Fin 2) (Fin 2) F) *
          !![(a : F), 0; 0, (a⁻¹ : F)]) :
    (A 0 1 = 0 ∧ A 1 0 = 0) ∨
      (A 0 0 = 0 ∧ A 1 1 = 0) := by
  have h00 := congrFun (congrFun heq (0 : Fin 2)) (0 : Fin 2)
  have h01 := congrFun (congrFun heq (0 : Fin 2)) (1 : Fin 2)
  have h10 := congrFun (congrFun heq (1 : Fin 2)) (0 : Fin 2)
  have h11 := congrFun (congrFun heq (1 : Fin 2)) (1 : Fin 2)
  simp [Matrix.mul_apply] at h00 h01 h10 h11
  by_cases hA00 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 0
  · right
    refine ⟨hA00, ?_⟩
    have hdet := A.property
    rw [Matrix.det_fin_two, hA00, zero_mul, zero_sub] at hdet
    have hA01 : A 0 1 ≠ 0 := by
      intro h
      rw [h, zero_mul, neg_zero] at hdet
      exact zero_ne_one hdet
    have hA10 : A 1 0 ≠ 0 := by
      intro h
      rw [h, mul_zero, neg_zero] at hdet
      exact zero_ne_one hdet
    have hbinvr_a : (b⁻¹ : F) * r = (a : F) := by
      apply mul_right_cancel₀ hA10
      simpa [mul_assoc, mul_comm] using h10
    by_contra hA11
    have hbinvr_ainv : (b⁻¹ : F) * r = (a⁻¹ : F) := by
      apply mul_right_cancel₀ hA11
      simpa [mul_assoc, mul_comm] using h11
    exact ha_ne_inv (hbinvr_a.symm.trans hbinvr_ainv)
  · left
    have hbr_a : (b : F) * r = (a : F) := by
      apply mul_right_cancel₀ hA00
      simpa [mul_assoc, mul_comm] using h00
    have hA01 : A 0 1 = 0 := by
      by_contra hA01
      have hbr_ainv : (b : F) * r = (a⁻¹ : F) := by
        apply mul_right_cancel₀ hA01
        simpa [mul_assoc, mul_comm] using h01
      exact ha_ne_inv (hbr_a.symm.trans hbr_ainv)
    refine ⟨hA01, ?_⟩
    have hdet := A.property
    rw [Matrix.det_fin_two, hA01, zero_mul, sub_zero] at hdet
    have hA11 : A 1 1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdet
      exact zero_ne_one hdet
    have hbinvr_ainv : (b⁻¹ : F) * r = (a⁻¹ : F) := by
      apply mul_right_cancel₀ hA11
      simpa [mul_assoc, mul_comm] using h11
    by_contra hA10
    have hbinvr_a : (b⁻¹ : F) * r = (a : F) := by
      apply mul_right_cancel₀ hA10
      simpa [mul_assoc, mul_comm] using h10
    exact ha_ne_inv (hbinvr_a.symm.trans hbinvr_ainv)

open scoped MatrixGroups commutatorElement in
theorem sq_eq_one_cases_three : ∀ y : SL(2, ZMod 3), y ^ 2 = 1 → y = 1 ∨ y = -1 := by
  decide +kernel

theorem subsingleton_specialLinear_of_lt_two {K : Type} [Field K] {m : ℕ}
    (hm : m < 2) : Subsingleton (Matrix.SpecialLinearGroup (Fin m) K) := by
  refine ⟨fun A B => Subtype.ext (Matrix.ext fun i j => ?_)⟩
  have hi := i.isLt
  obtain rfl : m = 1 := by omega
  have hA := A.2
  have hB := B.2
  rw [Matrix.det_unique] at hA hB
  rw [Subsingleton.elim i default, Subsingleton.elim j default, hA, hB]

lemma transvection_pow_eq_smul {F : Type*} [Field F] {i j : Fin 2} (hij : i ≠ j) (c : F)
    (n : ℕ) :
    (Matrix.SpecialLinearGroup.transvection hij c) ^ n =
      Matrix.SpecialLinearGroup.transvection hij ((n : F) * c) := by
  induction n with
  | zero => simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← Matrix.SpecialLinearGroup.transvection_add]
    congr 1
    push_cast
    ring

theorem wb_mul_00 {F : Type} [Field F] (A B : Matrix.SpecialLinearGroup (Fin 2) F) :
    (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem wb_mul_01 {F : Type} [Field F] (A B : Matrix.SpecialLinearGroup (Fin 2) F) :
    (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem wb_mul_10 {F : Type} [Field F] (A B : Matrix.SpecialLinearGroup (Fin 2) F) :
    (A * B).1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem wb_mul_11 {F : Type} [Field F] (A B : Matrix.SpecialLinearGroup (Fin 2) F) :
    (A * B).1 1 1 = A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

section

open Matrix
variable {F : Type*} [Field F]

theorem coe_eq_one_or_neg_one_of_mem_center {c : SpecialLinearGroup (Fin 2) F}
    (hc : c ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F)) :
    (c : Matrix (Fin 2) (Fin 2) F) = 1 ∨ (c : Matrix (Fin 2) (Fin 2) F) = -1 := by
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  rw [Fintype.card_fin] at hr
  rcases sq_eq_one_iff.mp hr with rfl | rfl
  · left
    rw [← hrc, map_one]
  · right
    rw [← hrc, map_neg, map_one]

end

section

open Matrix
variable {F : Type} [Field F]

theorem irrH_exists_sl2 (a : Fin 2 → F) (ha : a ≠ 0) :
    ∃ M : SpecialLinearGroup (Fin 2) F, (M : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0] = a := by
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1
      apply ha
      funext i
      fin_cases i <;> simp [h0, h1]
    refine ⟨⟨!![0, -(a 1)⁻¹; a 1, 0], by simp [det_fin_two_of, h1]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [h0]
  · refine ⟨⟨!![a 0, 0; a 1, (a 0)⁻¹], by simp [det_fin_two_of, h0]⟩, ?_⟩
    funext i
    fin_cases i <;> simp

theorem slCoeOne : ((1 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := rfl

theorem sl_transpose_one :
    SpecialLinearGroup.transpose (1 : SpecialLinearGroup (Fin 3) F) = 1 := by
  apply Subtype.ext
  change (1 : Matrix (Fin 3) (Fin 3) F)ᵀ = 1
  exact Matrix.transpose_one

theorem transvection_mulVec_hom {i j : Fin 3} (hij : i ≠ j) (b : F) (v : Fin 3 → F) :
    (SpecialLinearGroup.transvection hij b : Matrix (Fin 3) (Fin 3) F).mulVec v =
      v + Pi.single i (b * v j) := by
  rw [SpecialLinearGroup.transvection_coe, add_mulVec, one_mulVec, single_mulVec]
  rfl

end

section

open Matrix
variable {K : Type*} [Field K]

theorem SL_ext_vec {n : ℕ} {a b : Matrix.SpecialLinearGroup (Fin n) K}
    (h : ∀ v : Fin n → K, a • v = b • v) : a = b := by
  apply Subtype.ext
  rw [Matrix.ext_iff_mulVec]
  intro v
  have := h v
  rwa [Matrix.SpecialLinearGroup.smul_def, Matrix.SpecialLinearGroup.smul_def,
    Matrix.smul_eq_mulVec, Matrix.smul_eq_mulVec] at this

end

section

open Matrix
variable {K : Type*} [Field K] {r : ℕ}

end

section

open Matrix
variable {K : Type} [Field K]

end

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

lemma transpose_inv (A : Matrix.SpecialLinearGroup (Fin n) K) :
    Matrix.SpecialLinearGroup.transpose A⁻¹ = (Matrix.SpecialLinearGroup.transpose A)⁻¹ := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_transpose,
    Matrix.adjugate_transpose]

end

section

open Matrix
variable {d : ℕ} {p : ℕ} {K : Type} [Field K]

theorem pow_eq_one_of_pow_diagonal {D : SpecialLinearGroup (Fin d) K} {t : Fin d → K}
    (hD : (D : Matrix (Fin d) (Fin d) K) = diagonal t) (ht : ∀ i, t i ^ p = 1) :
    D ^ p = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow, hD, diagonal_pow, Matrix.SpecialLinearGroup.coe_one]
  have e : t ^ p = fun _ => (1 : K) := funext ht
  rw [e, diagonal_one]

end

section

open Matrix
variable {k : Type*} [Field k]

theorem transvection_pow_eq {i j : Fin 2} (hij : i ≠ j) (c : k) (m : ℕ) :
    SpecialLinearGroup.transvection hij c ^ m = SpecialLinearGroup.transvection hij (m • c) := by
  induction m with
  | zero => rw [pow_zero, zero_smul, SpecialLinearGroup.transvection_coeff_zero]
  | succ m ih => rw [pow_succ, ih, ← SpecialLinearGroup.transvection_add, succ_nsmul]

end

section

open scoped IsMulCommutative Matrix
variable {n : ℕ} {R : Type*} [CommRing R]

end

section

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
variable {F : Type*} [Field F]

theorem sl2_smul_vec (A : SL(2, F)) (x y : F) :
    A • (![x, y] : Fin 2 → F) =
      ![A.val 0 0 * x + A.val 0 1 * y, A.val 1 0 * x + A.val 1 1 * y] := by
  ext i
  fin_cases i <;>
    simp [show A • (![x, y] : Fin 2 → F) = A.val *ᵥ ![x, y] from rfl, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

end

section

open scoped Matrix
open Matrix
variable {n : ℕ}

theorem sl_mulVec_inv_self (s : SpecialLinearGroup (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    ((s⁻¹ : SpecialLinearGroup (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
      ((s : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ x) = x := by
  rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mulVec]

end

section

open scoped Matrix MatrixGroups
variable {K : Type} [Field K] {Mm : Type} [AddCommGroup Mm] [Module K Mm]

theorem s95f_rho_mul (ρ : SL(2, K) →* (Mm ≃ₗ[K] Mm)) (g h : SL(2, K)) (m : Mm) :
    ρ (g * h) m = ρ g (ρ h m) := by
  rw [map_mul]
  rfl

theorem s95f_rho_one (ρ : SL(2, K) →* (Mm ≃ₗ[K] Mm)) (m : Mm) : ρ 1 m = m := by
  rw [map_one]
  rfl

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F]

theorem inv_apply_00 (M : SL(2, F)) :
    ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 0 0 = (M : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  simp [Matrix.adjugate_fin_two]

theorem inv_apply_01 (M : SL(2, F)) :
    ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 0 1 = -(M : Matrix (Fin 2) (Fin 2) F) 0 1 := by
  simp [Matrix.adjugate_fin_two]

theorem inv_apply_10 (M : SL(2, F)) :
    ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 1 0 = -(M : Matrix (Fin 2) (Fin 2) F) 1 0 := by
  simp [Matrix.adjugate_fin_two]

theorem inv_apply_11 (M : SL(2, F)) :
    ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 1 1 = (M : Matrix (Fin 2) (Fin 2) F) 0 0 := by
  simp [Matrix.adjugate_fin_two]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem s16k_transpose_inv_pow {A : SL(2, K)} {n : ℕ} (h : A ^ n = 1) :
    (Matrix.SpecialLinearGroup.transpose A⁻¹) ^ n = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_transpose,
    ← Matrix.transpose_pow, ← Matrix.SpecialLinearGroup.coe_pow, inv_pow, h, inv_one]
  simp

end

section

open scoped MatrixGroups
open Matrix
variable {k : Type*} [Field k]

theorem exists_mul_ne_SL_two : ∃ a b : SL(2, k), a * b ≠ b * a := by
  set a : SL(2, k) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
  set b : SL(2, k) := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩
  refine ⟨a, b, fun h => ?_⟩
  have h00 := congrArg (fun g : SL(2, k) => (g : Matrix (Fin 2) (Fin 2) k) 0 0) h
  change ((a : Matrix (Fin 2) (Fin 2) k) * b) 0 0 = ((b : Matrix (Fin 2) (Fin 2) k) * a) 0 0
    at h00
  simp [a, b, Matrix.mul_apply, Fin.sum_univ_two] at h00

end

section

open scoped MatrixGroups
variable {F : Type} [Field F]

theorem SL_ext_entries {g h : SL(2, F)} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1)
    (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h :=
  Matrix.SpecialLinearGroup.ext g h fun i j => by fin_cases i <;> fin_cases j <;> assumption

theorem qd42_sl_map_subtype_injective (S : Subfield F) :
    Function.Injective (Matrix.SpecialLinearGroup.map S.subtype : SL(2, S) →* SL(2, F)) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have := congrArg (fun C : SL(2, F) => (C : Matrix (Fin 2) (Fin 2) F) i j) h
  simpa using this

theorem sl2_scalar_eq {A : SL(2, F)} {r : F} (hr : r ^ 2 = 1)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) r) : A = 1 ∨ A = -1 := by
  have h : r * r = 1 := by rw [← sq]; exact hr
  rcases mul_self_eq_one_iff.1 h with rfl | rfl
  · left
    apply Subtype.ext
    rw [hA]
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  · right
    apply Subtype.ext
    rw [hA]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K]

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {K : Type} [Field K]

end

section

open scoped MatrixGroups commutatorElement
open Matrix Matrix.SpecialLinearGroup
variable {F : Type*} [Field F]

theorem slTwoAct_def (A : SL(2, F)) (w : Fin 2 → F) :
    A • w = (A : Matrix (Fin 2) (Fin 2) F).mulVec w := rfl

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem exists_SL2_pow_three [CharP F 2] :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) F, g ^ 3 = 1 ∧ g ≠ 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨⟨!![0, 1; 1, 1], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination -h2
  · apply Subtype.ext
    show !![(0 : F), 1; 1, 1] ^ 3 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_three, Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  · intro h
    have := congrArg
      (fun g : Matrix.SpecialLinearGroup (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
    simp at this

end

section

open scoped commutatorElement
open Matrix
variable {m : ℕ} {F : Type} [Field F]

theorem transvection_inv' {i j : Fin (m + 1)} (hij : i ≠ j) (c : F) :
    (SpecialLinearGroup.transvection hij c)⁻¹ = SpecialLinearGroup.transvection hij (-c) := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← SpecialLinearGroup.transvection_add, neg_add_cancel,
    SpecialLinearGroup.transvection_coeff_zero]

end

section

open scoped commutatorElement MatrixGroups
variable {F : Type*} [Field F]

theorem mem_center_specialLinearGroup_two_iff {A : SL(2, F)} :
    A ∈ Subgroup.center SL(2, F) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    simp only [Fintype.card_fin] at hr
    have : (r - 1) * (r + 1) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp this with h | h
    · left
      apply Subtype.ext
      rw [← hrA, sub_eq_zero.mp h, Matrix.SpecialLinearGroup.coe_one, map_one]
    · right
      apply Subtype.ext
      rw [← hrA, eq_neg_of_add_eq_zero_left h, Matrix.SpecialLinearGroup.coe_neg, map_neg,
        map_one]
      simp
  · rintro (rfl | rfl)
    · exact one_mem _
    · rw [Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨-1, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp

end

section

variable {n : ℕ} {k : Type} [Field k]

open Matrix in
theorem injective_map_subtype' (k₀ : Subfield k) :
    Function.Injective (SpecialLinearGroup.map k₀.subtype :
      SpecialLinearGroup (Fin n) k₀ →* SpecialLinearGroup (Fin n) k) := by
  intro g g' hgg'
  refine Subtype.ext (Matrix.ext fun a b => Subtype.val_injective ?_)
  have h1 := congrArg (fun x : SpecialLinearGroup (Fin n) k =>
    (x : Matrix (Fin n) (Fin n) k) a b) hgg'
  simpa [SpecialLinearGroup.map_apply_coe] using h1

end

end

end CFSG

end

namespace CFSG.GH74.QTGen4.Recog.G23.P7
open scoped MatrixGroups
variable {G : Type} [Group G]

public theorem vc_card_L {L : Subgroup G} (eL : ↥L ≃* SL(2, ZMod 3)) : Nat.card ↥L = 24 := by
  rw [← sl23_card, Nat.card_congr eL.toEquiv]

end CFSG.GH74.QTGen4.Recog.G23.P7

namespace CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution
open scoped MatrixGroups commutatorElement

public theorem sl23_pow_four_of_two_power {s : SL(2, ZMod 3)} {k : ℕ} (h : s ^ 2 ^ k = 1) :
    s ^ 4 = 1 := by
  have h1 : orderOf s ∣ 12 := orderOf_dvd_of_pow_eq_one (sl2_three_pow_twelve s)
  have h2 : orderOf s ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  have h3 : a ≤ 2 := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ 3 ∣ orderOf s := by rw [ha]; exact pow_dvd_pow 2 hlt
    have := this.trans h1
    omega
  exact orderOf_dvd_iff_pow_eq_one.mp (by rw [ha]; exact (pow_dvd_pow 2 h3 : 2 ^ a ∣ 2 ^ 2))

end CFSG.ClassicalInvolution.Q3

namespace CFSG.CGT.PushingUpLit.CGT6K1

public theorem center_eq_bot_of_mulEquiv_specialLinear_two {X : Type} [Group X] {K : Type} [Field K]
    [CharP K 2] (e : X ≃* Matrix.SpecialLinearGroup (Fin 2) K) : Subgroup.center X = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hz' : e z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h := Subgroup.mem_center_iff.mp hz (e.symm g)
    simpa using congrArg e h
  rw [ShultStronglyClosedTI.linearCover_sl_center_eq_bot, Subgroup.mem_bot] at hz'
  rw [Subgroup.mem_bot]
  exact e.injective (by rw [hz', map_one])

end CFSG.CGT.PushingUpLit.CGT6K1

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem exists_sl2_vecMul {u x : Fin 2 → F} (hu : u ≠ 0) (hx : x ≠ 0) :
    ∃ A : SL(2, F), u ᵥ* (A : Matrix (Fin 2) (Fin 2) F) = x := by
  obtain ⟨B, hB⟩ := exists_sl2_mulVec_eq hu hx
  exact ⟨B.transpose, by rw [Matrix.SpecialLinearGroup.coe_transpose, Matrix.vecMul_transpose, hB]⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K136
open Matrix
open scoped MatrixGroups
variable (F : Type*) [Field F]

public theorem _root_.CFSG.CGT.PushingUpLit.A78.isSimpleGroup_SL2_charTwo [CharP F 2] (h4 : 4 ≤ Nat.card F) : IsSimpleGroup SL(2, F) := by
  have := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4
  exact ((QuotientGroup.quotientMulEquivOfEq (center_sl_eq_bot F)).trans
    QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K136

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open Matrix
variable {K : Type} [Field K]

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.QuasithinUnique.Lin2
open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

end CFSG.QuasithinUnique.Lin2

namespace CFSG.Quasithin.H11
open scoped MatrixGroups
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
public theorem mk_injective :
    Function.Injective (QuotientGroup.mk' (Subgroup.center SL(2, F))) := by
  intro x y hxy
  have h : x⁻¹ * y ∈ Subgroup.center SL(2, F) := QuotientGroup.eq.mp hxy
  rw [ShultStronglyClosedTI.linearCover_sl_center_eq_bot, Subgroup.mem_bot] at h
  exact inv_mul_eq_one.mp h

end CFSG.Quasithin.H11

namespace CFSG.GH74.GLS.Stage2.OddAut.SL2Odd
open scoped MatrixGroups commutatorElement
variable {K : Type} [Field K]

public theorem even_card_sl2 [Finite K] : Even (Nat.card SL(2, K)) := by
  rw [card_specialLinearGroup_two]
  by_cases hq : Even (Nat.card K)
  · exact hq.mul_right _
  · rw [Nat.not_even_iff_odd] at hq
    exact Even.mul_left (Nat.Odd.sub_odd hq.pow odd_one) _

end CFSG.GH74.GLS.Stage2.OddAut.SL2Odd

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.OmegaModel
open scoped MatrixGroups Matrix

public theorem diag2_ne_one {K : Type} [Field K] {s : K} (hs : s ≠ 0) (hs1 : s ≠ 1) :
    Matrix.SpecialLinearGroup.diag2 s hs ≠ 1 := by
  intro h
  have h00 := congrArg (fun x : SL(2, K) => (x : Matrix (Fin 2) (Fin 2) K) 0 0) h
  have hs_eq : s = 1 := by
    simpa [Matrix.SpecialLinearGroup.diag2_coe'] using h00
  exact hs1 hs_eq

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.OmegaModel
