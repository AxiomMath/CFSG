module

public import CFSG.Quasithin.Vol2.Ch11SecBL2UPSU
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Data.Finset.Slice

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecB

open CFSG.Open CFSG.Assembly.LowTwoRank

theorem card_psl_eq_ordA {K : Type} [Field K] [Finite K] {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = ordA (n - 1) (Nat.card K) := by
  rw [Nat.card_congr (projectiveSpecialLinearGroupEquivStatedProj n K).toEquiv,
    CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (by omega), ordA,
    Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm (n - 1) n]

end CFSG.Quasithin.Vol2.Ch11.SecB
