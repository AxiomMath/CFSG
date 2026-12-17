module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKFact2314Lin
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKFact2314Spin
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKFact2314Exc
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanCharPGen
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKxDefs
public import CFSG.Assembly.InCatalogConverse
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

open CFSG.Open CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Fact2314

namespace Bridge2314

theorem normalizer_le_subgroupOf {A : Type} [Group A] [Finite A] {L F J : Subgroup A} {f : ℕ}
    (hf : f.Prime) {Q : Subgroup L} (hQ : Q.map L.subtype = F)
    (hJ : ∀ S₀ : Subgroup A, S₀ ≤ F → 2 ≤ CFSG.Open.pRank f S₀ →
      Subgroup.normalizer (S₀ : Set A) ⊓ L ≤ J)
    {R : Subgroup L} (hRQ : R ≤ Q) (hR : 2 ≤ CFSG.Open.pRank f R) :
    Subgroup.normalizer (R : Set L) ≤ J.subgroupOf L := by
  intro g hg
  rw [Subgroup.mem_subgroupOf]
  have hS : R.map L.subtype ≤ F := (Subgroup.map_mono hRQ).trans hQ.le
  have hrank : 2 ≤ CFSG.Open.pRank f (R.map L.subtype) :=
    hR.trans (CFSG.SectionRank.pRank_le_map hf.one_lt L.subtype L.subtype_injective R)
  exact hJ _ hS hrank ⟨Quasithin.H13.Ch4.E443.coe_mem_normalizer_map hg, g.2⟩

theorem le_of_glbCore_two_eq_top {A : Type} [Group A] [Finite A] {L F J : Subgroup A} {f : ℕ}
    (hf : f.Prime) {Q : Sylow f L} (hQ : (Q : Subgroup L).map L.subtype = F)
    (hJ : ∀ S₀ : Subgroup A, S₀ ≤ F → 2 ≤ CFSG.Open.pRank f S₀ →
      Subgroup.normalizer (S₀ : Set A) ⊓ L ≤ J)
    (htop : CFSG.Open.GLBCore f 2 (Q : Subgroup L) = ⊤) : L ≤ J := by
  have hle : CFSG.Open.GLBCore f 2 (Q : Subgroup L) ≤ J.subgroupOf L := by
    unfold CFSG.Open.GLBCore
    apply sSup_le
    rintro N ⟨R, hRQ, hR, rfl⟩
    exact normalizer_le_subgroupOf hf hQ hJ hRQ hR
  rw [htop] at hle
  intro x hx
  exact Subgroup.mem_subgroupOf.mp (hle (Subgroup.mem_top ⟨x, hx⟩))

end Bridge2314

namespace Fact2314

section Certified


theorem charPGen2 : CharPGen2 :=
  charPGen2_of_charPGen2At
    (charPGen2At_or charPGen2At_sl (charPGen2At_or charPGen2At_sp (charPGen2At_or charPGen2At_su
      (charPGen2At_or charPGen2At_bOdd (charPGen2At_or charPGen2At_d
        (charPGen2At_or charPGen2At_twistedD charPGen2At_exceptional))))))
    fun _ _ _ hp2 hchar hrank => CFSG.AGLEmbedding.exists_family_of_odd hp2 hchar hrank

end Certified

end Fact2314

section Certified


theorem kFact2314_holds : KFact2314 := by
  intro A _ _ L F f hf hf2 hL hF J hJ
  obtain ⟨Q, hQ⟩ := hF
  obtain ⟨i, hi, ⟨e⟩⟩ := hL
  rcases i with ⟨p, hp⟩ | ⟨m, hm⟩ | d | s
  · exact False.elim hi
  · exact False.elim hi
  · obtain ⟨dd, hv⟩ := d
    obtain ⟨hchar, hdih, hree⟩ := hi
    have hs : IsSimpleGroup L :=
      e.isSimpleGroup_congr.mpr (CFSG.Assembly.lie_finite_simple ⟨dd, hv⟩).2
    have hrank : ¬ CFSG.AGLEmbedding.IsRankOneLieIndex dd := by
      rintro (⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨m, rfl⟩)
      · apply hdih
        simp only [TauCeti.LieTypeIndex.characteristic_A] at hchar
        simp only [IsDihedralTypeIndex]
        rw [hchar]
        exact hf2
      · apply hdih
        simp only [TauCeti.LieTypeIndex.characteristic_twistedA] at hchar
        simp only [IsDihedralTypeIndex]
        rw [hchar]
        exact hf2
      · exact hree trivial
    exact Bridge2314.le_of_glbCore_two_eq_top hf hQ hJ
      (Fact2314.charPGen2 L hs ⟨dd, hv⟩ ⟨e⟩ f hf hf2 hchar.symm hrank Q)
  · exact False.elim hi

end Certified

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
