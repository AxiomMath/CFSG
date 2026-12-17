module

public import CFSG.LocalAnalysis.ComponentClassification.AutL2FactsSquareProd
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.AutL2Facts
variable {L : Type*} [Group L] [Finite L]

public theorem inner_le_presSub : inner (L × L) ≤ presSub L := by
  rintro _ ⟨g, rfl⟩
  exact ⟨fun s => by simp [MulAut.conj_apply], fun t => by simp [MulAut.conj_apply]⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.AutL2Facts
variable {L : Type*} [Group L] [Finite L]

public theorem mem_inner_of_fstHom_sndHom (φ : presSub L) (h1 : fstHom φ ∈ inner L)
    (h2 : sndHom φ ∈ inner L) : (φ : MulAut (L × L)) ∈ inner (L × L) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨(a, b), MulEquiv.ext fun x => ?_⟩
  obtain ⟨s, t⟩ := x
  rw [presSub_apply, ← ha, ← hb]
  simp [MulAut.conj_apply]

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
