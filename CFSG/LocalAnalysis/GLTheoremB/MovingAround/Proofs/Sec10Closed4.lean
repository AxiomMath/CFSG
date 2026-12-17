module

public import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.Konvisser3
public import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.GL3Rank
public import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.Lemma113a

public section

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround

theorem input31_6_holds : Input31_6 :=
  input31_6_of_three input31_3_three input31_GL3Rank_holds

theorem lemma104_iv_holds : Lemma104_ivStatement :=
  lemma104_iv_of_input31_6 input31_6_holds

theorem lemma113_ii_piece0_holds : Lemma113_ii_piece0Statement :=
  lemma113_ii_piece0_of_input31_6 input31_6_holds

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110d
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremB.MovingAround
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem isSylowIn_inf' {p : ℕ} [Fact p.Prime] {X O R : Subgroup G} (hR : IsSylowIn p X R)
    (hOX : O ≤ X) (hXO : X ≤ Subgroup.normalizer (O : Set G)) : IsSylowIn p O (R ⊓ O) := by
  refine ⟨inf_le_right, hR.2.1.to_le inf_le_left, fun R' hR'O hR'p hle => ?_⟩
  obtain ⟨x, hxX, T, hTp, hTX, hRT, hR'T⟩ :=
    exists_conj_le_pGroup' hR.1 hR.2.1 (hR'O.trans hOX) hR'p
  have hTR : T = R := hR.2.2 T hTX hTp hRT
  rw [hTR] at hR'T
  have hO : GLBConj x O = O := gLBConj_eq_of_mem_normalizer (hXO hxX)
  have h1 : GLBConj x R' ≤ R ⊓ O := by
    refine le_inf hR'T ?_
    have := gLBConj_mono x hR'O
    rwa [hO] at this
  have h2 : Nat.card ↥R' ≤ Nat.card ↥(R ⊓ O) := by
    rw [← Lemma1112b.card_glbConj x R']
    exact Subgroup.card_le_of_le h1
  exact (Subgroup.eq_of_le_of_card_ge hle h2).symm

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110d
