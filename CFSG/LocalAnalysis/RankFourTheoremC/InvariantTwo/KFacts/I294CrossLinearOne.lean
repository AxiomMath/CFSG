module

public import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294CrossFamilies
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC

open CFSG.Open Subgroup

theorem crossSylowAbelianAt_linearOne {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.A 1 q).Valid) : CrossSylowAbelianAt ⟨.A 1 q, hv⟩ := by
  intro p hp hp5 hdp L _ _ hs ⟨e⟩ P
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hdp' : q.p ≠ p := by simpa using hdp
  have hK : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent := by
    rw [GaloisField.card _ _ q.exponent_pos.ne']
  have h7 : 7 ≤ Nat.card (GaloisField q.p q.exponent) := by
    rw [hK, ← TauCeti.PrimePower.card_def]
    exact seven_le_card_of_valid_A_one hv
  have hcop : Nat.Coprime p (Nat.card (GaloisField q.p q.exponent)) := by
    rw [hK]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp q.prime_p).2 (Ne.symm hdp'))
  let eL : L ≃* CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (GaloisField q.p q.exponent) :=
    e.trans (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv)
  have hcyc := CFSG.GorensteinWalter.psl2_sylow_isCyclic_of_coprime_field_card
    (GaloisField q.p q.exponent) hK h7 p (by omega) hcop
  exact isMulCommutative_sylow_of_mulEquiv_isCyclic eL hcyc P

theorem crossAt_linearOne {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.A 1 q).Valid) :
    CrossAt ⟨.A 1 q, hv⟩ :=
  crossAt_of_sylowAbelian (crossSylowAbelianAt_linearOne hv)

end CFSG.LocalAnalysis.RankFourTheoremC
