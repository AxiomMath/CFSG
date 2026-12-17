module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CoprimeRankTwo

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem le_of_forall_inf_centralizer_le_plane {p : ℕ} (hp : p.Prime) {B R O : Subgroup G}
    (hB : IsElemAbelian p B) (hBc : Nat.card B = p ^ 2) (hBR : B ≤ normalizer (R : Set G))
    (hcop : p.Coprime (Nat.card R))
    (h : ∀ y ∈ B, y ≠ 1 → R ⊓ centralizer ({y} : Set G) ≤ O) : R ≤ O := by
  obtain ⟨φ, hinj, hrange⟩ :=
    elementary_rank_two_has_coordinate_embedding p hp B hB 2 hBc le_rfl
  refine embedded_rank_two_signalizer_le_of_line_centralizers p hp φ R O (hrange.trans hBR)
    hcop fun v hv => ?_
  have hmem : φ (Multiplicative.ofAdd v) ∈ (φ.comp (coordinatePairLineHom v)).range :=
    ⟨Multiplicative.ofAdd 1, by simp [coordinatePairLineHom]⟩
  have hne : φ (Multiplicative.ofAdd v) ≠ 1 := fun h1 =>
    hv (by simpa using hinj (h1.trans (map_one φ).symm))
  exact (inf_le_inf_left R (centralizer_le (Set.singleton_subset_iff.mpr hmem))).trans
    (h _ (hrange ⟨_, rfl⟩) hne)

end CFSG.LocalAnalysis.RankThreeTheoremC
