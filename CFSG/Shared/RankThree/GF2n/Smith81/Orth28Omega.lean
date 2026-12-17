module

public import CFSG.RankThree.OrthogonalInvolutions.Dickson
import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.Commutator
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.RankThree.GF2n.Smith81.Orth28Omega
import CFSG.RankThree.GF2n.Stroth80.Sec310ClOmegaPlusFour

namespace CFSG.StandardType.ClassicalBlocks

public theorem ggJSo1_omegaGroup_le_commutator
    {ι K : Type} [Fintype ι] [Field K] [Fintype K] [CharP K 2]
    (Φ : QuadraticForm K (ι → K))
    (hΦ : (QuadraticMap.polarBilin Φ).Nondegenerate)
    (h4 : 4 ≤ Fintype.card ι) (h5 : 5 ≤ Fintype.card ι) :
    CFSG.RankThree.OrthogonalInvolutions.omegaGroup Φ hΦ ≤
      ⁅TauCeti.QuadraticMap.orthogonalGroup Φ, TauCeti.QuadraticMap.orthogonalGroup Φ⁆ := by
  have hdim : Module.finrank K (ι → K) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card K
  have h4' : 4 ≤ Module.finrank K (ι → K) := by rw [hdim]; exact h4
  have h5' : 5 ≤ Module.finrank K (ι → K) := by rw [hdim]; exact h5
  refine (CFSG.RankThree.GF2n.Smith81.omegaGroup_le_elementaryGroup_of_four_le
    (V := ι → K) hΦ h4').trans ?_
  by_cases hK2 : Nat.card K = 2
  · have : CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.IsF2 K :=
      CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.IsF2.of_natCard_eq_two hK2
    exact CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.elementaryGroup_le_commutator
      (V := ι → K) hΦ (Or.inl h5')
  · obtain ⟨c, hc0, hc1⟩ := ggJSo1_exists_ne_zero_ne_one_of_card_ne_two (K := K) hK2
    exact CFSG.RankThree.GF2n.Stroth80.Classify.elementaryGroup_le_commutator
      (V := ι → K) hΦ hc0 hc1

end CFSG.StandardType.ClassicalBlocks
