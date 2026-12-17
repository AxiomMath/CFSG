module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoBenderHypIICover
public import CFSG.RankThree.SteinbergR3ESuzukiFieldSplitting
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.ComponentClassification.RankTwoBender

open CFSG.ComponentClassification.OuterAutomorphisms

theorem suzukiInvolutoryInner : SuzukiInvolutoryInner := by
  intro a ha Y _ eY α hα
  obtain ⟨eS⟩ := CFSG.SignalizerFunctorTheorem.NearModels.Suzuki.nonempty_mulEquiv_sz_suzukiGroup a
  have hK : Nat.card (GaloisField 2 (2 * a + 1)) = 2 ^ (2 * a + 1) :=
    GaloisField.card (p := 2) (n := 2 * a + 1) (by omega)
  have hodd := (CFSG.RankThree.Automorphisms.Suzuki_full_field_automorphism_splitting a ha
    (GaloisField 2 (2 * a + 1)) hK).2.2.2.2.2.2
  rw [← Nat.card_congr (equivalence (eY.trans eS)).toEquiv] at hodd
  have hq : (QuotientGroup.mk α : Outer Y) = 1 :=
    eq_one_of_sq_eq_one_of_odd_card hodd (by rw [pow_two, ← QuotientGroup.mk_mul, hα]; rfl)
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff α).1 hq
  exact ⟨y, hy.symm⟩

end CFSG.ComponentClassification.RankTwoBender
