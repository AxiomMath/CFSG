module

public import CFSG.Adapters.CatalogueFieldBridges.Linear

public section

namespace CFSG.ClassicalGroups.SpecialLinear

open CFSG.Open Matrix

instance finite_lie_A (m : ℕ) (Q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A m Q).Valid) :
    Finite (TauCeti.CFSGIndex.lie
      (⟨TauCeti.LieTypeIndex.A m Q, hv⟩ : TauCeti.ValidLieTypeIndex)).Group := by
  have : Fact Q.p.Prime := ⟨Q.prime_p⟩
  let F := GaloisField Q.p Q.exponent
  have hFcard : Nat.card F = Q.p ^ Q.exponent :=
    GaloisField.card Q.p Q.exponent Q.exponent_pos.ne'
  have hQcard : Q.card = Q.p ^ Q.exponent := TauCeti.PrimePower.card_def Q
  have hk : Nat.card F = Q.card := by rw [hFcard, hQcard]
  obtain ⟨e⟩ :=
    CFSG.Adapters.CatalogueFieldBridges.nonempty_projectiveSL_mulEquiv_lie (n := m) (k := F) Q hv hk
  exact Finite.of_equiv (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL (m + 1) F)
    e.toEquiv

end CFSG.ClassicalGroups.SpecialLinear

end
