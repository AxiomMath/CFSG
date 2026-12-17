module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Basic
import CFSG.Goldschmidt.Steps.G310Basic
import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L63Perfect
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.LocalAnalysis.RankFourTheoremC.PEmpty.P65Basic
import CFSG.Shared.LocalAnalysis.RankFourTheoremC.PEmpty.P65Defs_2

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.AGLEmbedding Subgroup
open CFSG.LocalAnalysis.RankThreeTheoremC (SmallRankPlane SmallRankSylowTwo smallRankR
  smallRankIsQ8D8)

variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x z : G}

theorem p65_mSide (hKA : KFactP65Single) (hKB : KFactP65Multi)
    (hS : Situation G p P M) (hx : Point P M x) (hz : Central P z) {T : Subgroup G}
    (hT : SmallRankSylowTwo P M T) (hp5 : p = 5) (hR : smallRankIsQ8D8 (smallRankR x z T))
    {f : ℕ} (hf : f.Prime) (_hf2 : f ≠ 2) (hfp : f ≠ p) {F : Subgroup G}
    (hF : IsMaxFInvariantIn f (zpowers x ⊔ zpowers z) M F) :
    Open.pRank p (P : Subgroup G) ≤ Open.pRank p (M ⊓ normalizer (F : Set G)) ∧
    ((∀ m ∈ M, ∃ d ∈ rankThreePrimeCore p M, ∃ n ∈ M ⊓ normalizer (F : Set G), m = d * n) ∨
     (∀ E : Subgroup G, E ≤ M → IsElemAbelian p E → Nat.card E = p ^ p →
        ∃ a ∈ E, a ≠ 1 ∧ ∃ b ∈ E, b ≠ 1 ∧
          ∀ g ∈ M ⊓ normalizer (E : Set G), g * a * g⁻¹ ∉ zpowers b)) := by
  have hprime := hS.prime
  have hpl := p65_plane65 hS hx hz
  have hchar : M ⊓ centralizer (pCoreOf 2 M : Set G) ≤ pCoreOf 2 M :=
    hS.toGlobal.d1Global.charTwo M hS.loc.maxLocal.1
  by_cases hcon : HasPrimeConstraint (G := M) p
  ·
    obtain ⟨h1, h2⟩ := p65_covering_of_le_core hS hx hz hf hfp hF
      (fusionIsSylowIn_of_isMax hS hx hz hcon hf hfp hF).1
    exact ⟨h1, Or.inl h2⟩
  · obtain ⟨L₀, hL₀, -, -, hL₀p, -⟩ := isKProper_not_hasPrimeConstraint_catalog_component
      hS.toGlobal.d1Global.kProper M (fun h => hx.not_le (h ▸ le_top)) p hprime hcon
    by_cases huniq : ∃ L : Subgroup (M ⧸ primeComplementCore (G := M) p), IsComponentOf L ⊤ ∧
        p ∣ Nat.card L ∧ ∀ K : Subgroup (M ⧸ primeComplementCore (G := M) p),
          IsComponentOf K ⊤ → p ∣ Nat.card K → K = L
    ·
      have hcop : Nat.Coprime p (Nat.card F) := by
        have : Fact f.Prime := ⟨hf⟩
        obtain ⟨k, hk⟩ := hF.1.2.1.exists_card_eq
        rw [hk]
        exact Nat.Coprime.pow_right k ((Nat.coprime_primes hprime hf).mpr hfp.symm)
      have hFD : F ≤ rankThreePrimeCore p M :=
        hKA G p P M x z T hpl hchar hp5 hT hR huniq F hF.1.1 hcop hF.1.2.2
      obtain ⟨h1, h2⟩ := p65_covering_of_le_core hS hx hz hf hfp hF hFD
      exact ⟨h1, Or.inl h2⟩
    ·
      obtain ⟨K, hK, hKp, hKL⟩ : ∃ K : Subgroup (M ⧸ primeComplementCore (G := M) p),
          IsComponentOf K ⊤ ∧ p ∣ Nat.card K ∧ K ≠ L₀ := by
        by_contra hno
        push Not at hno
        exact huniq ⟨L₀, hL₀, hL₀p, hno⟩
      obtain ⟨h1, h2⟩ := hKB G p P M x z hpl ⟨K, L₀, hK, hKp, hL₀, hL₀p, hKL⟩
      exact ⟨h1 f F hf hfp hF, Or.inr h2⟩

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
