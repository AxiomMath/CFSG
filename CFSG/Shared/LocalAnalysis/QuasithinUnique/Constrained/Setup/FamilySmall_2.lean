module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.K148
open CFSG.Open
open scoped MatrixGroups LinearAlgebra.Projectivization

public theorem exists_mulEquiv_sl2_of_isL2 {X : Type} [Group X] {n : ℕ} (h : IsL2 X n) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2 ^ n ∧ Nonempty (X ≃* SL(2, F)) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := n) (by rw [← Nat.card_eq_fintype_card, hK])
  exact ⟨K, inferInstance, inferInstance, hK,
    ⟨e.trans (CFSG.QuasithinUnique.Setup.Family.statedProjSL_two_equiv K)⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.K148
