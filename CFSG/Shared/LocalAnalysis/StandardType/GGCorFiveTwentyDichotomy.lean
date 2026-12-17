module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyExcRefl
public import CFSG.LocalAnalysis.StandardType.GGNbrBalance
import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyDichotomy

namespace CFSG.StandardType

public theorem normalizer_of_tb_rootGen_qFour (hL : GGLBalanceInput)
    (hP : GGStdSubPrimeInput) {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} (hHyp : GGCorFiveTwentyHyp p B Bs x L D J) [Fact p.Prime]
    (T : GGExcReflTBData p Bs L J) (hLg : GGRootCompGenAvoiding p Bs L)
    (hKg : ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K → GGRootCompGenAvoiding p Bs K) :
    Subgroup.normalizer (Bs : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G) := by
  have hp : p.Prime := hHyp.1.1.2.2.2.2.2.1.1
  have hp2 : p ≠ 2 := hHyp.1.1.2.2.2.2.2.1.2.1
  have hJL : ggAutomizer J Bs ≤ ggAutomizer L Bs :=
    ggAutomizer_mono Bs (hHyp.1.2.2.1.2.2.2.2.2.1.1.trans inf_le_left)
  have hE : ∃ ρ : MulAut ↥Bs, ∀ t : MulAut ↥Bs, GGIsReflection p t → t ∈ ggAutomizer ⊤ Bs →
      (∀ φ ∈ ggAutNormalClosure L J Bs, t * φ = φ * t) → t = ρ := by
    by_cases hex : ∃ t : MulAut ↥Bs, GGIsReflection p t ∧ t ∈ ggAutomizer ⊤ Bs ∧
        ∀ φ ∈ ggAutNormalClosure L J Bs, t * φ = φ * t
    · obtain ⟨ρ, hρ, hρA, hρc⟩ := hex
      exact ⟨ρ, fun t ht htA htc => T.unique hp2 hHyp.2.2.2.1 hJL ht htA htc hρ hρA hρc⟩
    · exact ⟨1, fun t ht htA htc => absurd ⟨t, ht, htA, htc⟩ hex⟩
  obtain ⟨ρ, hρ⟩ := hE
  have hG0 : GGHypCompInG0 p B Bs x L D J := by
    refine ⟨ρ, fun t Jt htρ hr hind hJC hpc => ?_⟩
    by_contra hJt
    refine htρ (hρ t hr ?_ ?_)
    · obtain ⟨g, -, hgN, hg⟩ := hind
      exact mem_ggAutomizer_iff.mpr ⟨g, Subgroup.mem_top g, hgN, hg⟩
    · exact commutes_ggAutNormalClosure_of_not_le hp (le_ggG0_left p B x L D J)
        (fun t Jt hr hind hJC hpc => ggDichotomy_of_hyp hL hP hHyp hr hind hJC hpc) hr hind hJC
        hpc hJt
  exact normalizer_le_normalizer_ggG0 hp hG0 hLg hKg

end CFSG.StandardType
