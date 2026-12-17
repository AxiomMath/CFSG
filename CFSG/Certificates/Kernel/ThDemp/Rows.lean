module

public import CFSG.Certificates.Kernel.Th.Spec.Big
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Data.Nat.Init

public section

namespace CFSG.Certificates.ThDemp.Rows

open CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec

theorem testBit_cn (n p : ℕ) :
    (rep 1 256 n).testBit p = decide (p % 256 = 0 ∧ p / 256 < n) := by
  rw [Bool.eq_iff_iff, Spec.testBit_rep_one, decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨p / 256, h.2, by omega⟩

theorem rep_lt (s : ℕ) (hs : 0 < s) (m : ℕ) : rep 1 s m < 2 ^ (s * m) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨i, hi, rfl⟩ := (Spec.testBit_rep_one s m j).1 h
  have : s * i < s * m := Nat.mul_lt_mul_of_pos_left hi hs
  omega

@[expose] def xsB (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xsB f n ^^ f n

@[expose] def stepP (c rm A B k : ℕ) : ℕ :=
  ((A >>> k) &&& c) * rm &&& ((B >>> (k * 256)) &&& rm) * c

@[expose] noncomputable def mulBn (c rm A B n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => mstep c rm A B acc k (k * 256)) n

theorem mulB_eq_mulBn (c rm A B : ℕ) : mulB c rm A B = mulBn c rm A B 248 := rfl

theorem mulBn_succ (c rm A B n : ℕ) :
    mulBn c rm A B (n + 1) = mulBn c rm A B n ^^^ stepP c rm A B n := rfl

theorem testBit_stepP {n A B k : ℕ} (p : ℕ) :
    (stepP (rep 1 256 n) (2 ^ 248 - 1) A B k).testBit p =
      (decide (p % 256 < 248 ∧ p / 256 < n) &&
        (A.testBit (256 * (p / 256) + k) && B.testBit (256 * k + p % 256))) := by
  unfold stepP
  rw [Nat.testBit_and]
  have hu : ∀ q, ((A >>> k) &&& rep 1 256 n).testBit q = true → q % 256 = 0 := by
    intro q hq
    rw [Nat.testBit_and, testBit_cn, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.1
  have hv : ((B >>> (k * 256)) &&& (2 ^ 248 - 1)) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Spec.testBit_mul_pred hu 248 (by omega), Spec.testBit_mul_rep hv n, Nat.testBit_and,
    Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, testBit_cn,
    Nat.testBit_two_pow_sub_one]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have e1 : 256 * (p / 256) % 256 = 0 := by omega
  have e2 : 256 * (p / 256) / 256 = p / 256 := by omega
  rw [e1, e2, Nat.add_comm k, Nat.mul_comm k]
  simp only [true_and]
  tauto

theorem testBit_mulBn {n A B : ℕ} (p : ℕ) : ∀ m, m ≤ 248 →
    (mulBn (rep 1 256 n) (2 ^ 248 - 1) A B m).testBit p =
      (decide (p % 256 < 248 ∧ p / 256 < n) &&
        xsB (fun k => A.testBit (256 * (p / 256) + k) && B.testBit (256 * k + p % 256)) m)
  | 0, _ => by simp [mulBn, xsB]
  | m + 1, hm => by
    rw [mulBn_succ, Nat.testBit_xor, testBit_mulBn p m (by omega), testBit_stepP p, xsB]
    cases decide (p % 256 < 248 ∧ p / 256 < n) <;> simp

theorem testBit_mulB_rows (n A B p : ℕ) :
    (mulB (rep 1 256 n) (2 ^ 248 - 1) A B).testBit p =
      (decide (p % 256 < 248 ∧ p / 256 < n) &&
        xsB (fun k => A.testBit (256 * (p / 256) + k) && B.testBit (256 * k + p % 256)) 248) := by
  rw [mulB_eq_mulBn, testBit_mulBn p 248 le_rfl]

@[expose] noncomputable def vecBn (rm v M m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k acc => Nat.xor acc (Nat.mul (Nat.land (Nat.shiftRight v k) 1)
      (Nat.land (Nat.shiftRight M (Nat.mul k 256)) rm))) m

theorem vecB_eq_vecBn (rm v M : ℕ) : vecB rm v M = vecBn rm v M 248 := rfl

theorem vecBn_succ (rm v M m : ℕ) : vecBn rm v M (m + 1) =
    vecBn rm v M m ^^^ (((v >>> m) &&& 1) * ((M >>> (m * 256)) &&& rm)) := rfl

theorem testBit_vecBn (v M j : ℕ) : ∀ m, m ≤ 248 →
    (vecBn (2 ^ 248 - 1) v M m).testBit j = (decide (j < 248) &&
      xsB (fun k => v.testBit k && M.testBit (256 * k + j)) m)
  | 0, _ => by simp [vecBn, xsB]
  | m + 1, hm => by
    rw [vecBn_succ, Nat.testBit_xor, testBit_vecBn v M j m (by omega), testBit_vecTerm, xsB]
    cases decide (j < 248) <;> cases v.testBit m <;> cases M.testBit (256 * m + j) <;>
      cases xsB (fun k => v.testBit k && M.testBit (256 * k + j)) m <;> rfl

theorem testBit_vecB (v M j : ℕ) : (vecB (2 ^ 248 - 1) v M).testBit j = (decide (j < 248) &&
    xsB (fun k => v.testBit k && M.testBit (256 * k + j)) 248) := by
  rw [vecB_eq_vecBn, testBit_vecBn v M j 248 le_rfl]

theorem xsB_congr {f g : ℕ → Bool} : ∀ m, (∀ k < m, f k = g k) → xsB f m = xsB g m
  | 0, _ => rfl
  | m + 1, h => by
    rw [xsB, xsB, xsB_congr m (fun k hk => h k (by omega)), h m (by omega)]

theorem row_mulB {n r : ℕ} (hr : r < n) (A B : ℕ) :
    (mulB (rep 1 256 n) (2 ^ 248 - 1) A B >>> (256 * r)) &&& (2 ^ 248 - 1) =
      vecB (2 ^ 248 - 1) ((A >>> (256 * r)) &&& (2 ^ 248 - 1)) B := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, testBit_mulB_rows,
    testBit_vecB]
  by_cases hj : j < 248
  · have e1 : (256 * r + j) % 256 = j := by omega
    have e2 : (256 * r + j) / 256 = r := by omega
    rw [e1, e2]
    simp only [hj, hr, and_self, decide_true, Bool.true_and, Bool.and_true]
    refine xsB_congr 248 fun k hk => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    simp [hk]
  · simp [hj]

theorem mulB_lt (n A B : ℕ) : mulB (rep 1 256 n) (2 ^ 248 - 1) A B < 2 ^ (256 * n) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [testBit_mulB_rows]
  have : ¬ j / 256 < n := by
    intro h
    have := Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ j (by omega : 0 < 256)) (Nat.mul_le_mul_left 256 h)
    omega
  simp [this]

end CFSG.Certificates.ThDemp.Rows

end
