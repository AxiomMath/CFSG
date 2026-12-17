module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Defs
public import CFSG.LocalAnalysis.GLTheoremA.Basic

namespace CFSG.LocalAnalysis.GLTheoremA.L6364
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem centralizerQuot_eq_centModSubgroup (p : ℕ) (L : Subgroup G) :
    CFSG.HardMathSupport.Solomon.LocalBalance.centralizerQuot L (GLAPPrimeCoreOf p L) =
      centModSubgroup p L := by
  ext g
  constructor
  · rintro ⟨hgL, -, hg⟩
    exact ⟨hgL, fun l hl => by simpa [commutatorElement_def] using hg l hl⟩
  · rintro ⟨hgL, hg⟩
    exact ⟨hgL, normalizer_le_normalizer_glaPPrimeCoreOf p L hgL,
      fun l hl => by simpa [commutatorElement_def] using hg l hl⟩

end CFSG.LocalAnalysis.GLTheoremA.L6364
