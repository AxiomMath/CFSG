module

public import Mathlib
public import Certificates.Data.CFSGNative.HS.SmallF2
public import CFSG.Blueprint.NativeSporadic
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Blueprint.NativeSporadic_3

public section

namespace CFSG.Sporadic.SmallF2

open Native Finset
open scoped Matrix

@[expose] def toVecD (d : ℕ) (x : ℕ) : Fin d → ZMod 2 := fun j => if x.testBit j.val then 1 else 0

theorem toVecD_apply (d x : ℕ) (j : Fin d) : toVecD d x j = if x.testBit j.val then 1 else 0 :=
  rfl

theorem toVecD_xor (d x y : ℕ) : toVecD d (x ^^^ y) = toVecD d x + toVecD d y := by
  funext j
  simp only [toVecD, Nat.testBit_xor, Pi.add_apply]
  cases x.testBit j.val <;> cases y.testBit j.val <;> decide

theorem toVecD_zero (d : ℕ) : toVecD d 0 = 0 := by
  funext j; simp [toVecD]

theorem toVecD_injective {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : toVecD d x = toVecD d y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < d
  · have := congrFun h ⟨j, hj⟩
    simp only [toVecD] at this
    cases hxj : x.testBit j <;> cases hyj : y.testBit j <;> simp_all
  · have hle : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]

theorem foldl_xor_toVecD (d : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℕ) (m init : ℕ) :
    toVecD d ((List.range m).foldl (fun acc i => if P i then acc ^^^ g i else acc) init) =
      toVecD d init + ∑ i ∈ range m, if P i then toVecD d (g i) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ,
      ← add_assoc, ← ih]
    split_ifs <;> simp [toVecD_xor]

theorem foldl_or_testBit (f : ℕ → Bool) (m i : ℕ) :
    ((List.range m).foldl (fun acc j => if f j then acc ||| (1 <<< j) else acc) 0).testBit i =
      (decide (i < m) && f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with hf
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases him : i = m
      · subst him; simp [hf]
      · have h1 : (i < m + 1) ↔ (i < m) := by omega
        simp [h1, Ne.symm him]
    · rw [ih]
      by_cases him : i = m
      · subst him; simp [hf]
      · have h1 : (i < m + 1) ↔ (i < m) := by omega
        simp [h1]

theorem ofBits_testBit (d : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (ofBits d f).testBit i = (decide (i < d) && f i) :=
  foldl_or_testBit f d i

theorem ofBits_lt (d : ℕ) (f : ℕ → Bool) : ofBits d f < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [ofBits_testBit]
  simp; omega

theorem toVecD_ofBits (d : ℕ) (f : ℕ → Bool) (j : Fin d) :
    toVecD d (ofBits d f) j = if f j.val then 1 else 0 := by
  rw [toVecD_apply, ofBits_testBit]
  simp [j.isLt]

@[expose] def rowsMatrix (d : ℕ) (R : Array ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => toVecD d (R[i.val]?.getD 0) j

theorem rowsMatrix_apply (d : ℕ) (R : Array ℕ) (i j : Fin d) :
    rowsMatrix d R i j = toVecD d (R[i.val]?.getD 0) j := rfl

theorem toVecD_vecMulN (d : ℕ) (R : Array ℕ) (v : ℕ) :
    toVecD d (vecMulN d R v) = toVecD d v ᵥ* rowsMatrix d R := by
  unfold vecMulN
  rw [foldl_xor_toVecD, toVecD_zero, zero_add]
  funext k
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, rowsMatrix_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    (if v.testBit i = true then toVecD d (R[i]?.getD 0) else 0) k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toVecD_apply]
  split_ifs <;> simp

theorem rowsMatrix_mulVec (d : ℕ) (R : Array ℕ) (v : ℕ) :
    rowsMatrix d R *ᵥ toVecD d v = toVecD d (vecMulN d (transposeRows d R) v) := by
  rw [toVecD_vecMulN]
  have : rowsMatrix d (transposeRows d R) = (rowsMatrix d R)ᵀ := by
    ext j i
    rw [Matrix.transpose_apply, rowsMatrix_apply, rowsMatrix_apply]
    unfold transposeRows
    simp only [Array.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some]
    rw [toVecD_ofBits, toVecD_apply]
  rw [this, Matrix.vecMul_transpose]

theorem rowsMatrix_transposeRows (d : ℕ) (R : Array ℕ) :
    rowsMatrix d (transposeRows d R) = (rowsMatrix d R)ᵀ := by
  ext j i
  rw [Matrix.transpose_apply, rowsMatrix_apply, rowsMatrix_apply]
  unfold transposeRows
  simp only [Array.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some]
  rw [toVecD_ofBits, toVecD_apply]

theorem rowsMatrix_mulRows (d : ℕ) (X Y : Array ℕ) :
    rowsMatrix d (mulRows d X Y) = rowsMatrix d X * rowsMatrix d Y := by
  ext i k
  rw [Matrix.mul_apply, rowsMatrix_apply]
  unfold mulRows
  rw [Array.getElem?_map]
  simp only [rowsMatrix_apply]
  cases X[i.val]? with
  | none => simp [toVecD_zero]
  | some x =>
    rw [Option.map_some, Option.getD_some, Option.getD_some, toVecD_vecMulN]
    rfl

theorem rowsMatrix_idRows (d : ℕ) : rowsMatrix d (idRows d) = 1 := by
  ext i j
  rw [rowsMatrix_apply, Matrix.one_apply]
  unfold idRows
  simp only [Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  rw [toVecD_apply, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h, h']

theorem rowsMatrix_powRows (d : ℕ) (M : Array ℕ) (e : ℕ) :
    rowsMatrix d (powRows d M e) = rowsMatrix d M ^ e := by
  induction e with
  | zero => rw [pow_zero]; exact rowsMatrix_idRows d
  | succ e ih => rw [powRows, rowsMatrix_mulRows, ih, pow_succ]

theorem decode_apply_eq_decodeEntries' (d : ℕ) (s : String) (i j : Fin d) :
    CFSG.Blueprint.NativeSporadic.decode 2 d 1 s i j =
      (((Th.Native.decodeEntries s)[i.val * d + j.val]?.getD 0 : ℕ) : ZMod 2) := by
  unfold Th.Native.decodeEntries
  rw [J3.wsChar_eq_asciiWhitespace]
  rfl

theorem rowsMatrix_rowsOfPayload (d : ℕ) (s : String) :
    rowsMatrix d (rowsOfPayload d s) = CFSG.Blueprint.NativeSporadic.decode 2 d 1 s := by
  ext i j
  rw [decode_apply_eq_decodeEntries', rowsMatrix_apply]
  unfold rowsOfPayload
  simp only [Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  rw [toVecD_ofBits, List.getElem?_toArray, natCast_zmod_two']

end CFSG.Sporadic.SmallF2

end

namespace CFSG.Sporadic.Co1.Module.Odd
open CFSG.Sporadic.SmallF2

public theorem toVecD_image_Iio : toVecD 24 '' Set.Iio (2 ^ 24) = Set.univ := by
  have hinj : Set.InjOn (toVecD 24) (Set.Iio (2 ^ 24)) :=
    fun x hx y hy h => toVecD_injective hx hy h
  refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
  rw [Set.ncard_univ, Set.InjOn.ncard_image hinj, Set.ncard_Iio_nat]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end CFSG.Sporadic.Co1.Module.Odd

namespace CFSG.Monster.B.TwoA.Fischer.Cert
open CFSG.Sporadic.SmallF2
open scoped Matrix

public theorem toVecD_one_shiftLeft (d : ℕ) (i : Fin d) : toVecD d (1 <<< (i : ℕ)) = Pi.single i 1 := by
  funext j
  rw [toVecD_apply, Nat.one_shiftLeft, Nat.testBit_two_pow, Pi.single_apply]
  by_cases h : j = i
  · subst h
    simp
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e.symm)
    simp [h, h']

end CFSG.Monster.B.TwoA.Fischer.Cert

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1T
open CFSG.Sporadic.SmallF2

public theorem _root_.CFSG.HardMathSupport.Dickson.I271.TabCo1.toVecD_shiftLeft24 (i : Fin 24) : toVecD 24 (1 <<< i.val) = Pi.single i 1 := by
  funext j
  rw [toVecD_apply, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h
    simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h', Ne.symm h]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1T

namespace CFSG.KC.Co1Orb
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.SmallF2.Native

public theorem _root_.CFSG.Sporadic.Co1.Module.transposeRows_lt (M : Array Nat) (j : Nat) :
    (CFSG.Sporadic.SmallF2.Native.transposeRows 24 M)[j]?.getD 0 < 2 ^ 24 := by
  unfold CFSG.Sporadic.SmallF2.Native.transposeRows
  by_cases hj : j < 24
  · simp only [Array.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]
    exact ofBits_lt _ _
  · simp [hj]

end CFSG.KC.Co1Orb

namespace CFSG.KS.SporSch.M24.RigL
open CFSG.Sporadic.SmallF2.Native

public theorem _root_.CFSG.KC.Co2SmithS.ofBits8_lt (f : Nat → Bool) : ofBits 8 f < 2 ^ 8 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [CFSG.Sporadic.SmallF2.ofBits_testBit]
  have : ¬ i < 8 := by omega
  simp [this]

end CFSG.KS.SporSch.M24.RigL
