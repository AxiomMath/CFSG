module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J3KFacts
public import CFSG.RankThree.Asc83Table.E27
public import CFSG.RankThree.PartTwo.Sec4.Item417Res4ProofJ3
public import CFSG.RankThree.PartTwo.Sec21.Item21Early2ProofFour

public section

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction

open CFSG.RankThree.Asc83Table CFSG.RankThree.PartTwo.Sec4 CFSG.RankThree.PartTwo.Sec4 Subgroup

theorem isElemAbelian_iff {p : ℕ} {G : Type*} [Group G] {E : Subgroup G} :
    CFSG.Assembly.IsElemAbelian p E ↔
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ ∀ a ∈ E, a ^ p = 1 := by
  rw [isElemAbelian_iff_isElementaryAbelian, RankThree.PartOne.Sec9B.isElementaryAbelian_iff_forall]

theorem IsExtOf.of_mulEquiv {X X' A B : Type*} [Group X] [Group X'] [Group A] [Group B]
    (f : X ≃* X') (h : IsExtOf X A B) : IsExtOf X' A B := by
  obtain ⟨K, hK, ⟨eB⟩, ⟨eA⟩⟩ := h
  refine ⟨K.map f.toMonoidHom, hK.map _ f.surjective, ⟨?_⟩, ⟨?_⟩⟩
  · exact (MulEquiv.subgroupMap f K).symm.trans eB
  · refine (QuotientGroup.congr K (K.map f.toMonoidHom) f rfl).symm.trans eA

theorem card_eq_pow_of_isElemAbelian_of_equiv_J3
    {Q : Type} [Group Q]
    (e : Q ≃* CFSG.Blueprint.NativeSporadic.Carrier .J3)
    {D : Subgroup Q} (hD : CFSG.Assembly.IsElemAbelian 3 D) : ∃ k ≤ 3, Nat.card D = 3 ^ k := by
  have hmap := LocalAnalysis.RankThreeTheoremC.r1s_isElemAbelian_map e.toMonoidHom hD
  obtain ⟨k, hk3, hk⟩ := Res417Four.exists_card_eq_of_isElemAbelian_J3
    (D := D.map e.toMonoidHom) hmap
  have hc := Subgroup.card_map_of_injective (f := e.toMonoidHom) (K := D) e.injective
  exact ⟨k, hk3, by rw [← hc]; exact hk⟩

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
