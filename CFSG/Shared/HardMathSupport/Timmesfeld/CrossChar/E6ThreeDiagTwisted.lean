module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.E6ThreeDiagTwisted
public import CFSG.LocalAnalysis.ComponentClassification.InnAutDerived

namespace CFSG.LocalAnalysis.GLTheoremA.T263.DX
open CFSG.Open
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.ComponentClassification.OuterAutomorphisms (innAutDerived)

public theorem mem_range_twistedE6InndiagConj_of_mem_innAutDerived {ℓ f : ℕ} (hℓ : ℓ.Prime)
    (hf : 1 ≤ f) {K : Type} [Field K] [Finite K] (hK : Nat.card K = (ℓ ^ f) ^ 2) (σ : K ≃+* K)
    (hσ : ∀ c, σ c = c ^ (ℓ ^ f)) {β : MulAut ↥(twistedE6RootGroup K σ)}
    (hβ : β ∈ innAutDerived ↥(twistedE6RootGroup K σ)) :
    β ∈ (twistedE6InndiagConj K σ).range := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Θ, -, -, hker, -⟩, -⟩ :=
    twisted_E6_all_characteristic_exact_automorphism_normal_form hℓ hf K hK σ hσ
  have hKf : Nat.card K = ℓ ^ (2 * f) := by rw [hK, ← pow_mul, mul_comm]
  have hcyc : IsCyclic (RingAut K) :=
    (CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic hℓ K hKf).2
  have hΘ : innAutDerived ↥(twistedE6RootGroup K σ) ≤ Θ.ker := by
    refine sup_le ?_ ?_
    · rw [hker]
      exact le_sup_left
    · exact excres_commutator_le_ker Θ
        fun x y => hcyc.isMulCommutative.is_comm.comm x y
  rw [range_twistedE6InndiagConj, ← hker]
  exact hΘ hβ

end CFSG.LocalAnalysis.GLTheoremA.T263.DX
