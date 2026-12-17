module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Census423Three.LinUniGlue

public section

namespace CFSG.AGLEmbeddingD2.Wilson.Census423Three

open CFSG CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.RankThreeEven (projSL projSU projSp)

@[expose] def G2Census423 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (X : Type) [Group X] [Finite X],
    Blueprint.ChevalleyExceptionalModel X .G2 p 1 → CFSG.IsQuasisimple X →
      Subgroup.center X = ⊥ → Census423 X

theorem k423Inner46Three_of_g2 (hG2 : G2Census423) : K423Inner46Three := by
  intro X _ _ h hq hZ _
  obtain ⟨p, hp, h3, hcase⟩ := h
  have : IsSimpleGroup X := Quasithin.H13.Ch4.FFG2.isSimpleGroup_of_quasisimple hq hZ
  rcases hcase with hm | he | ⟨h1, he⟩ | ⟨h2, he⟩
  · exact hG2 p h3 X hm hq hZ
  · obtain ⟨e⟩ := he
    exact census423_of_projSp h3 hZ e
  · obtain ⟨e⟩ := he
    exact census423_of_projSU_four h3 h1 hZ e
  · obtain ⟨e⟩ := he
    exact census423_of_projSL_four h3 h2 hZ e

end CFSG.AGLEmbeddingD2.Wilson.Census423Three
