module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.Adapters.LinearCatalog
import CFSG.Timmesfeld.Orders.ClassicalLinear

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem kuL2_carrier {q' : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.A 1 q').Valid) (hq4 : 4 ≤ q'.card) :
    IsSimpleGroup (TauCeti.CFSGIndex.lie ⟨.A 1 q', hv⟩).Group ∧
      Nat.card (TauCeti.CFSGIndex.lie ⟨.A 1 q', hv⟩).Group =
        q'.card * (q'.card ^ 2 - 1) / Nat.gcd 2 (q'.card - 1) := by
  have : Fact q'.p.Prime := ⟨q'.prime_p⟩
  have hK : Nat.card (GaloisField q'.p q'.exponent) = q'.card := by
    rw [TauCeti.PrimePower.card_def]
    exact GaloisField.card q'.p q'.exponent q'.exponent_pos.ne'
  let ePSL := CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q' hv
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin (1 + 1))
      (GaloisField q'.p q'.exponent)) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [hK]; exact hq4)
  refine ⟨ePSL.isSimpleGroup, ?_⟩
  have h1 := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL
    (K := GaloisField q'.p q'.exponent) (n := 2) (by norm_num)
  rw [hK] at h1
  rw [Nat.card_congr (ePSL.trans
    (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2
      (GaloisField q'.p q'.exponent))).toEquiv, h1]
  simp [Finset.Icc_self]

end CFSG.LocalAnalysis.GLTheoremA
