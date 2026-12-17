module

public import CFSG.Open.LocalVocabulary
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.LocalAnalysis.SectionRank.SQT

namespace CFSG.Open
variable {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}

public theorem isElemAbelian_iff_isElementaryAbelian :
    IsElemAbelian p E ↔ CFSG.IsElementaryAbelian p E :=
  (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p E).symm

end CFSG.Open

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1210

public theorem join_zpowers_isElemAbelian_gen {G : Type} [Group G] {p : ℕ} {C : Subgroup G} {x : G}
    (hC : CFSG.Open.IsElemAbelian p C) (hxp : x ^ p = 1) (hCx : ∀ c ∈ C, c * x = x * c) :
    CFSG.Open.IsElemAbelian p (C ⊔ Subgroup.zpowers x : Subgroup G) := by
  have : CFSG.IsElementaryAbelian p C :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p C).2 hC
  have : CFSG.IsElementaryAbelian p (Subgroup.zpowers x) :=
    CFSG.IsElementaryAbelian.zpowers_of_pow_eq_one hxp
  have hle : Subgroup.zpowers x ≤ Subgroup.centralizer (C : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_iff.2 fun c hc => hCx c hc
  have hY : CFSG.IsElementaryAbelian p (C ⊔ Subgroup.zpowers x : Subgroup G) :=
    CFSG.IsElementaryAbelian.sup_of_le_centralizer hle
  exact (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p _).1 hY

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1210
