module

import CFSG.GH74.GLS.Stage1.Thm3.Sec7.GrpA
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CanonicalPerfectLifts
public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15GNBridgeB
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.LocalAnalysis.RankThreeUC.S15 Subgroup

theorem isSylowOf_inf_sup {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {Q H N A : Subgroup X} (hQ : CFSG.ABGLocalTools.IsSylowOf p Q H) (hNH : N ≤ H)
    (hN : (N.subgroupOf H).Normal) (hAQ : A ≤ Q) :
    CFSG.ABGLocalTools.IsSylowOf p (Q ⊓ (A ⊔ N)) (A ⊔ N) := by
  have hHnormN : H ≤ normalizer (N : Set X) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNH).mp hN
  have hAnormN : A ≤ normalizer (N : Set X) := hAQ.trans (hQ.le.trans hHnormN)
  have hAnormQ : A ≤ normalizer (Q : Set X) := hAQ.trans Q.le_normalizer
  have hAnormQN : A ≤ normalizer ((Q ⊓ N : Subgroup X) : Set X) :=
    (le_inf hAnormQ hAnormN).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hQN : CFSG.ABGLocalTools.IsSylowOf p (Q ⊓ N) N :=
    hQ.inf_of_le_normalizer hNH hHnormN
  have hQNindex : ¬ p ∣ (Q ⊓ N).relIndex N := by
    rw [CFSG.ABGLocalTools.isSylowOf_iff] at hQN
    exact hQN.2.2
  refine CFSG.ABGLocalTools.isSylowOf_iff.mpr
    ⟨inf_le_right, hQ.isPGroup.to_le inf_le_left, ?_⟩
  let T : Subgroup X := (Q ⊓ N) ⊔ A
  have hTle : T ≤ Q ⊓ (A ⊔ N) :=
    sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_right)) (le_inf hAQ le_sup_left)
  have hTle' : T ≤ A ⊔ N := sup_le (inf_le_right.trans le_sup_right) le_sup_left
  have hAT : Nat.card ↥T * Nat.card ↥(A ⊓ N) = Nat.card ↥(Q ⊓ N) * Nat.card ↥A := by
    have h := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf
      (A := Q ⊓ N) (B := A) hAnormQN
    have hinf : (Q ⊓ N) ⊓ A = A ⊓ N := by
      rw [inf_comm (Q ⊓ N) A, ← inf_assoc, inf_eq_left.mpr hAQ]
    rwa [hinf] at h
  have hAN : Nat.card ↥(A ⊔ N) * Nat.card ↥(A ⊓ N) = Nat.card ↥A * Nat.card ↥N := by
    have h := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf
      (A := N) (B := A) hAnormN
    rw [sup_comm N A, inf_comm N A, mul_comm (Nat.card ↥N)] at h
    exact h
  have hTA : T.relIndex (A ⊔ N) * Nat.card ↥T = Nat.card ↥(A ⊔ N) := by
    have h := Subgroup.relIndex_mul_card T (A ⊔ N)
    rwa [inf_eq_left.mpr hTle'] at h
  have hQNN : (Q ⊓ N).relIndex N * Nat.card ↥(Q ⊓ N) = Nat.card ↥N := by
    have h := Subgroup.relIndex_mul_card (Q ⊓ N) N
    rwa [inf_eq_left.mpr inf_le_right] at h
  have hTindex : T.relIndex (A ⊔ N) = (Q ⊓ N).relIndex N := by
    have hposA : 0 < Nat.card ↥A := Nat.card_pos
    have hposQN : 0 < Nat.card ↥(Q ⊓ N) := Nat.card_pos
    have key : T.relIndex (A ⊔ N) * Nat.card ↥(Q ⊓ N) = Nat.card ↥N := by
      have e : T.relIndex (A ⊔ N) * Nat.card ↥(Q ⊓ N) * Nat.card ↥A
          = Nat.card ↥N * Nat.card ↥A := by
        calc T.relIndex (A ⊔ N) * Nat.card ↥(Q ⊓ N) * Nat.card ↥A
            = T.relIndex (A ⊔ N) * (Nat.card ↥T * Nat.card ↥(A ⊓ N)) := by
              rw [hAT]; ring
          _ = (T.relIndex (A ⊔ N) * Nat.card ↥T) * Nat.card ↥(A ⊓ N) := by ring
          _ = Nat.card ↥(A ⊔ N) * Nat.card ↥(A ⊓ N) := by rw [hTA]
          _ = Nat.card ↥A * Nat.card ↥N := hAN
          _ = Nat.card ↥N * Nat.card ↥A := by ring
      exact Nat.eq_of_mul_eq_mul_right hposA e
    exact Nat.eq_of_mul_eq_mul_right hposQN (by rw [key, hQNN])
  have hdiv : (Q ⊓ (A ⊔ N)).relIndex (A ⊔ N) ∣ (Q ⊓ N).relIndex N := by
    rw [← hTindex]
    exact Subgroup.relIndex_dvd_of_le_left (A ⊔ N) hTle
  intro hdvd
  exact hQNindex (hdvd.trans hdiv)

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
