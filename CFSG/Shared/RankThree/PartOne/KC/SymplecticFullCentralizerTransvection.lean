module

public import CFSG.RankThree.PartOne.KC.SymplecticFullCentralizerTransvection
import CFSG.ClassicalGroups.Alternating.Generation

namespace CFSG.RankThree.PartOne.CTP
open CFSG.RankThree.PartOne.KCSpFull
open CFSG.RankThree.Classical
open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Alternating
open CFSG.LocalAnalysis.ComponentInitial
variable {r : ℕ} {K : Type} [Field K] {v : Fin r ⊕ Fin r → K} {a : Fin r ⊕ Fin r → K}

public theorem closure_spTransvection_eq_top :
    Subgroup.closure {g : StatedSp r K | ∃ (v : Fin r ⊕ Fin r → K) (t : K),
      g = spTransvection v t} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : spLin r K g ∈ bilinIsometryGroup (spForm r K) := by
    rw [KCSpIsotypic.bilinIsometryGroup_eq_sesqUnitaryGroup, ← range_spLin]
    exact ⟨g, rfl⟩
  rw [alternating_transvection_generation spForm_isAlt spForm_nondegenerate] at h1
  have h2 : spLin r K g ∈ (Subgroup.closure {g : StatedSp r K | ∃ (v : Fin r ⊕ Fin r → K) (t : K),
      g = spTransvection v t}).map (spLin r K) := by
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_ h1
    rintro _ ⟨a, c, rfl⟩
    exact ⟨spTransvection a c, ⟨a, c, rfl⟩, spLin_spTransvection a c⟩
  obtain ⟨h, hh, hhg⟩ := h2
  rwa [← spLin_injective hhg]

end CFSG.RankThree.PartOne.CTP
