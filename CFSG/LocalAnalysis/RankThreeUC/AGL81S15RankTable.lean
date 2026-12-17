module

public import CFSG.LocalAnalysis.AGLEmbedding.WeakBlockDefs

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

open CFSG.AGLEmbedding

@[expose] noncomputable def eP (Q r : ℕ) : ℕ := orderOf (Q : ZMod r)

@[expose] noncomputable def eM (Q r : ℕ) : ℕ := orderOf (-(Q : ZMod r))

@[expose] noncomputable def eS (Q r : ℕ) : ℕ := orderOf ((Q : ZMod r) ^ 2)

@[expose] noncomputable def rkLin (m : ℕ) (eps : Bool) (Q r z : ℕ) : ℕ :=
  if (if eps then eP Q r else eM Q r) = 1 then
    m - 1 - (if ¬ r ∣ z ∧ r ∣ m ∧ 4 ≤ m ∧
        padicValNat r (if eps then Q - 1 else Q + 1) ≤ padicValNat r m then 1 else 0)
  else m / (if eps then eP Q r else eM Q r)

@[expose] noncomputable def rkSp (l Q r : ℕ) : ℕ := l / eS Q r

@[expose] noncomputable def rkOmMinus (l Q r : ℕ) : ℕ :=
  l / eS Q r - (if eP Q r ∣ l then 1 else 0)

@[expose] noncomputable def rkOmPlus (l Q r : ℕ) : ℕ :=
  if eP Q r ∣ 2 * l ∧ ¬ eP Q r ∣ l then 2 * l / eP Q r - 1 else l / eS Q r

@[expose] noncomputable def rkG2 (Q r : ℕ) : ℕ :=
  if eS Q r = 1 then 2 else if eS Q r = 3 then 1 else 0

@[expose] noncomputable def mRankChev : TauCeti.LieTypeIndex → ℕ → ℕ → ℕ
  | .A l Q, r, z => rkLin (l + 1) true Q.card r z
  | .twistedA l Q, r, z => rkLin (l + 1) false Q.card r z
  | .B l Q, r, _ => rkSp l Q.card r
  | .D l Q, r, _ => rkOmPlus l Q.card r
  | .twistedD l Q, r, _ => rkOmMinus l Q.card r
  | .G2 Q, r, _ => rkG2 Q.card r
  | _, _, _ => 0

@[expose] def LieOddRankChev : Prop :=
  ∀ (K : Type) [Group K] [Finite K], CFSG.Open.IsQuasisimple K →
    ∀ d : TauCeti.ValidLieTypeIndex, IsClassicalOrG2Index d.1 →
      Nonempty ((K ⧸ Subgroup.center K) ≃* (TauCeti.CFSGIndex.lie d).Group) →
      ∀ r : ℕ, r.Prime → r ≠ 2 →
        CFSG.Open.pRank r (⊤ : Subgroup K) = mRankChev d.1 r (Nat.card (Subgroup.center K))

@[expose] def LieOddRankAlt : Prop :=
  ∀ (K : Type) [Group K] [Finite K], CFSG.Open.IsQuasisimple K → ∀ n : ℕ, 5 ≤ n →
    Nonempty ((K ⧸ Subgroup.center K) ≃* alternatingGroup (Fin n)) →
    ∀ r : ℕ, r.Prime → r ≠ 2 → CFSG.Open.pRank r (⊤ : Subgroup K) = n / r

@[expose] def LieOddRankSmall : Prop :=
  ∀ (K : Type) [Group K] [Finite K], CFSG.Open.IsQuasisimple K →
    ∀ r : ℕ, r.Prime → r ≠ 2 →
      ((∃ q : TauCeti.PrimePower, ∃ d : TauCeti.ValidLieTypeIndex, q.card = 7 ∧ d.1 = .A 1 q ∧
          Nonempty ((K ⧸ Subgroup.center K) ≃* (TauCeti.CFSGIndex.lie d).Group)) →
        CFSG.Open.pRank r (⊤ : Subgroup K) = if r = 3 ∨ r = 7 then 1 else 0) ∧
      ((∃ q : TauCeti.PrimePower, ∃ d : TauCeti.ValidLieTypeIndex, q.card = 3 ∧
          d.1 = .twistedA 2 q ∧
          Nonempty ((K ⧸ Subgroup.center K) ≃* (TauCeti.CFSGIndex.lie d).Group)) →
        CFSG.Open.pRank r (⊤ : Subgroup K) = if r = 3 then 2 else if r = 7 then 1 else 0)

structure LieOddRankTable : Prop where
  chev : LieOddRankChev
  alt : LieOddRankAlt
  small : LieOddRankSmall

end CFSG.LocalAnalysis.RankThreeUC.S15

end

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.LocalAnalysis.RankThreeUC.S15

public lemma _root_.CFSG.LocalAnalysis.RankThreeUC.S15.rank_eq_two_of_in1512_aux_rkLin_true (m Q r z : ℕ) :
    rkLin m true Q r z = (if eP Q r = 1 then
      m - 1 - (if ¬ r ∣ z ∧ r ∣ m ∧ 4 ≤ m ∧
        padicValNat r (Q - 1) ≤ padicValNat r m then 1 else 0)
      else m / eP Q r) := by
  simp [rkLin]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.LocalAnalysis.RankThreeUC.S15

public lemma _root_.CFSG.LocalAnalysis.RankThreeUC.S15.rank_eq_two_of_in1512_aux_rkLin_false (m Q r z : ℕ) :
    rkLin m false Q r z = (if eM Q r = 1 then
      m - 1 - (if ¬ r ∣ z ∧ r ∣ m ∧ 4 ≤ m ∧
        padicValNat r (Q + 1) ≤ padicValNat r m then 1 else 0)
      else m / eM Q r) := by
  simp [rkLin]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem eS_two_pow_three (n : ℕ) : eS (2 ^ n) 3 = 1 := by
  have hc : ((2 ^ n : ℕ) : ZMod 3) = (2 : ZMod 3) ^ n := by norm_num
  unfold eS
  rw [orderOf_eq_one_iff, hc, ← pow_mul, mul_comm, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide,
    one_pow]

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem eM_two_pow_three (n : ℕ) : eM (2 ^ n) 3 = if Even n then 2 else 1 := by
  have hc : ((2 ^ n : ℕ) : ZMod 3) = (2 : ZMod 3) ^ n := by norm_num
  have hev : ∀ k : ℕ, (2 : ZMod 3) ^ (2 * k) = 1 := fun k => by
    rw [pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  unfold eM
  rw [hc]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul k), hev k]
    exact orderOf_eq_prime (by decide) (by decide)
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)), pow_succ, hev k,
      one_mul]
    exact orderOf_eq_one_iff.mpr (by decide)

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem eP_two_pow_three (n : ℕ) : eP (2 ^ n) 3 = if Even n then 1 else 2 := by
  have hc : ((2 ^ n : ℕ) : ZMod 3) = (2 : ZMod 3) ^ n := by norm_num
  have hev : ∀ k : ℕ, (2 : ZMod 3) ^ (2 * k) = 1 := fun k => by
    rw [pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  unfold eP
  rw [hc]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul k), hev k, orderOf_one]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)), pow_succ, hev k,
      one_mul]
    exact orderOf_eq_prime (by decide) (by decide)

end CFSG.LocalAnalysis.RankThreeUC.S15
