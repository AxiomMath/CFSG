module

public import CFSG.RankThree.PartTwo.Sec4.RonanK432Defs
import CFSG.Models.PGL
import CFSG.RankThree.PartTwo.Sec4.RonanK432Transport
import CFSG.Blueprint.SourceClassicalTransport
import CFSG.LocalAnalysis.RankThreeUC.OddRankOneQuotient.OddRankOneQuotient
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.K332Route

open CFSG.Blueprint CFSG.PGLModel
open CFSG.RankThree.PartTwo.Sec4.RonanK432 (GoodRow)

theorem goodRow_quot_of_simple {L : Type} [Group L] [Finite L] (hs : IsSimpleGroup L)
    (hna : ∃ a b : L, a * b ≠ b * a) (h : GoodRow L) : GoodRow (L ⧸ Subgroup.center L) := by
  obtain ⟨e⟩ := nonempty_quotCenter_mulEquiv (center_eq_bot_of_simple' hs hna)
  exact CFSG.RankThree.PartTwo.Sec4.RonanK432.GoodRow.of_mulEquiv e.symm h

theorem nonempty_projSL_of_lieModel {S : Type} [Group S] {n p f : ℕ} [Fact p.Prime]
    (h : LieModel S .PSL n p f) : Nonempty (S ≃* projSL n (GaloisField p f)) := by
  exact (CFSG.Blueprint.EvenSource.nonempty_mulEquiv_of_statedClassicalModel
    (h.statedClassicalModel (by decide))
    (statedClassicalModel_of_mulEquiv_projSL h.admissible (MulEquiv.refl _)))

theorem nonempty_projSU_of_lieModel {S : Type} [Group S] {n p f : ℕ} [Fact p.Prime]
    (h : LieModel S .PSU n p f) : Nonempty (S ≃* projSU n p f) := by
  exact (CFSG.Blueprint.EvenSource.nonempty_mulEquiv_of_statedClassicalModel
    (h.statedClassicalModel (by decide))
    (statedClassicalModel_of_mulEquiv_projSU h.admissible (MulEquiv.refl _)))

theorem nonempty_projSp_of_lieModel {S : Type} [Group S] {n p f : ℕ} [Fact p.Prime]
    (h : LieModel S .PSp n p f) : Nonempty (S ≃* projSp n (GaloisField p f)) := by
  exact (CFSG.Blueprint.EvenSource.nonempty_mulEquiv_of_statedClassicalModel
    (h.statedClassicalModel (by decide))
    (statedClassicalModel_of_mulEquiv_projSp h.admissible (MulEquiv.refl _)))

theorem isCatalogGroup_quot {L : Type} [Group L] (hK : CFSG.Open.IsKGroup L)
    (hq : CFSG.IsQuasisimple L) : CFSG.Open.IsCatalogGroup (L ⧸ Subgroup.center L) := by
  have := hq.2.1
  refine
    Open.IsKGroup.isCatalogGroup_of_surjective
      hK ⊤ hq.2.2 ((QuotientGroup.mk' (Subgroup.center L)).comp (⊤ : Subgroup L).subtype) ?_
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) x
  exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩

theorem pRank_quot_le_one {L : Type} [Group L] [Finite L]
    (h : CFSG.Open.pRank 3 (⊤ : Subgroup L) ≤ 1) :
    CFSG.Open.pRank 3 (⊤ : Subgroup (L ⧸ Subgroup.center L)) ≤ 1 := by
  have h1 : CFSG.pRank 3 L ≤ 1 := by
    rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
    exact h
  have h2 := CFSG.LocalAnalysis.RankThreeUC.OddRankOneQuotient.pRank_le_one_of_surjective
    Nat.prime_three (by norm_num) h1 (QuotientGroup.mk' (Subgroup.center L))
    (QuotientGroup.mk'_surjective _)
  rwa [CFSG.SectionRank.pRank_eq_open_pRank_top] at h2

end CFSG.LocalAnalysis.UniquenessCase.UCK.K332Route
