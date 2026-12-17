module

public import CFSG.CharacterTheory.TwoRankLowerBound.CharacterBasis
import CFSG.CharacterTheory.TwoRankLowerBound.CharacterConjugateInverse
import CFSG.CharacterTheory.TwoRankLowerBound.VirtualNormOne

namespace CFSG.Semidihedral.Principal.CyclicInversion
open scoped BigOperators Classical
open CFSG.TwoRankLowerBound.Helpers
universe u
variable {G : Type u} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
public theorem exists_conj_label (basis : FiniteIrreducibleCharacterBasis G) (θ : basis.index) :
    ∃ θ' : basis.index, ∀ g, (basis.representation θ').character g =
      starRingEnd ℂ ((basis.representation θ).character g) := by
  let data : FiniteComplexRepresentation G :=
    { vector := Module.Dual ℂ (basis.representation θ).vector
      representation := (basis.representation θ).representation.dual }
  have hchar : ∀ g, data.character g = (basis.representation θ).character g⁻¹ :=
    fun g => Representation.char_dual _ g
  have hnorm : characterPairing data.character data.character = 1 := by
    have h := characterPairing_irreducible (basis.representation θ) (basis.representation θ)
      (basis.irreducible θ) (basis.irreducible θ)
    rw [ite_eq_left rfl] at h
    rw [← h]
    unfold characterPairing
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hchar, hchar, inv_inv, mul_comm]
  obtain ⟨θ', hθ'⟩ := character_norm_one_basis_character basis data hnorm
  refine ⟨θ', fun g => ?_⟩
  rw [hθ', hchar, finite_character_conjugate_inverse]

end CFSG.Semidihedral.Principal.CyclicInversion
