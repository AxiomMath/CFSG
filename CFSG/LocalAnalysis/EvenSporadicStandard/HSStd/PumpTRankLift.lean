module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.PumpTCoverElem

public section

namespace CFSG.EvenSporadicStandard.HSStd.PumpT

open Equiv Subgroup CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverLift

theorem three_le_pRank_of_e8Datum_quotient {J X : Type*} [Group J] [Finite J] [Group X]
    (e : J ⧸ Subgroup.center J ≃* X) {a₁ a₂ a₃ n : X} (h : E8Datum a₁ a₂ a₃ n) :
    3 ≤ CFSG.pRank 2 J := by
  refine three_le_pRank_of_e8Datum (φ := e.toMonoidHom.comp (QuotientGroup.mk' _))
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) ?_ h
  intro x hx
  have h1 : e (QuotientGroup.mk' (Subgroup.center J) x) = 1 := hx
  rw [map_eq_one_iff _ e.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact h1

namespace A8Datum

noncomputable def embed {n : ℕ} (hn : 8 ≤ n) :
    alternatingGroup (Fin 8) →* alternatingGroup (Fin n) :=
  ((Perm.viaEmbeddingHom (Fin.castLEEmb hn)).comp (alternatingGroup (Fin 8)).subtype).codRestrict
    _ fun σ => by
      rw [Perm.mem_alternatingGroup, MonoidHom.comp_apply, Perm.viaEmbeddingHom_apply,
        Perm.viaEmbedding, Perm.sign_extendDomain]
      exact σ.2

theorem embed_injective {n : ℕ} (hn : 8 ≤ n) : Function.Injective (embed hn) := by
  intro σ τ h
  exact Subtype.ext (Perm.viaEmbeddingHom_injective (Fin.castLEEmb hn) (congrArg Subtype.val h))

end A8Datum

theorem three_le_pRank_alt_cover {J : Type*} [Group J] [Finite J] {n : ℕ} (hn : 8 ≤ n)
    (e : J ⧸ Subgroup.center J ≃* alternatingGroup (Fin n)) : 3 ≤ CFSG.pRank 2 J :=
  three_le_pRank_of_e8Datum_quotient e
    (A8Datum.datum.map (A8Datum.embed hn) (A8Datum.embed_injective hn))

end CFSG.EvenSporadicStandard.HSStd.PumpT
