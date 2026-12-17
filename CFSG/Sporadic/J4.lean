
module


public import CFSG.Sporadic.J4.Simple
public import Certificates.Certificate3084

public section

namespace CFSG.Sporadic.J4

open CFSG.Blueprint

theorem j4Facts : J4Facts := Certificates.certificate3084

theorem isSimpleGroup_J4 : IsSimpleGroup NativeSporadic.J4 :=
  @MulEquiv.isSimpleGroup _ _ _ _ (J4Facts.simple j4Facts) (seedEquiv j4Facts.mat)

theorem fam_j4_simplicity :
    Finite NativeSporadic.J4 ∧ Nontrivial NativeSporadic.J4 ∧
    IsSimpleGroup NativeSporadic.J4 :=
  ⟨Finite.of_equiv _ (seedEquiv j4Facts.mat).toEquiv.symm, isSimpleGroup_J4.toNontrivial,
    isSimpleGroup_J4⟩

theorem card_J4 :
    Nat.card NativeSporadic.J4 = 86775571046077562880 := by
  rw [Nat.card_congr (seedEquiv j4Facts.mat).toEquiv, J4Facts.cardJ j4Facts]

end CFSG.Sporadic.J4

end

namespace CFSG.Sporadic.J4Schreier
open CFSG.Sporadic.J4
open scoped Matrix

public theorem _root_.CFSG.Sporadic.J4.QT2.card_J_factored :
    Nat.card J = 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43 := by
  rw [J4Facts.cardJ j4Facts]; norm_num

end CFSG.Sporadic.J4Schreier

namespace CFSG.Sporadic.J4.QT2

public theorem not_twentyfive_dvd_card_J : ¬ 25 ∣ Nat.card J := by
  rw [J4Facts.cardJ j4Facts]
  norm_num

end CFSG.Sporadic.J4.QT2

namespace CFSG.Quasithin.H13.KGT3J4
open CFSG.Sporadic.J4

public theorem center_J_eq_bot : Subgroup.center J = ⊥ := by
  have hF := j4Facts
  have : IsSimpleGroup J := J4Facts.simple hF
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center J) with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := J) 2
      (by rw [J4Facts.cardJ hF]; norm_num)
    have hN : (Subgroup.zpowers x).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have hc : g ∈ Subgroup.center J := h ▸ Subgroup.mem_top g
      rw [Subgroup.mem_center_iff] at hc
      rw [← hc n, mul_inv_cancel_right]
      exact hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) with h1 | h1
    · rw [Subgroup.zpowers_eq_bot] at h1
      rw [h1, orderOf_one] at hx
      norm_num at hx
    · have h2 := congrArg (fun K : Subgroup J => Nat.card K) h1
      simp only [Nat.card_zpowers, hx, Subgroup.card_top, J4Facts.cardJ hF] at h2
      norm_num at h2

end CFSG.Quasithin.H13.KGT3J4
