module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81I.Section9.LowDimSection.Inputs
public import CFSG.GH74.GLS.LU.Local.FiveSL2
public import CFSG.Quasithin.Vol2.Ch10SecDClA

public section

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

open MatrixGroups CFSG.LocalAnalysis.ComponentInitial

private theorem nonempty_quotCenter_equiv_statedProj_statedSp {Y : Type} [Group Y] {n : ℕ}
    {K : Type} [Field K] (e : Y ≃* CFSG.Open.StatedSp n K) :
    Nonempty ((Y ⧸ Subgroup.center Y) ≃* CFSG.Open.StatedProj (CFSG.Open.StatedSp n K)) :=
  ⟨(QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)).trans
    (QuotientGroup.quotientMulEquivOfEq (LieType.Universal.Symplectic.center_eq n K))⟩

private theorem nonempty_quotCenter_equiv_psl2 {Y : Type} [Group Y] {F : Type} [CommRing F]
    (e : Y ≃* SL(2, F)) : Nonempty ((Y ⧸ Subgroup.center Y) ≃* PSL(2, F)) :=
  ⟨QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)⟩

private theorem nonempty_psl2_nine_equiv_alt_six :
    Nonempty (PSL(2, GaloisField 3 2) ≃* alternatingGroup (Fin 6)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  refine unique_field_nine_projective_linear_alternating_six_isomorphism (GaloisField 3 2) ?_
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)]
  norm_num

theorem spFourQuasisimpleLowDim_of (hM : MitchellSpFourList) : SpFourQuasisimpleLowDim := by
  intro q _ hq Y hY hYq
  rcases hM q hq Y hY hYq with h | h | h | h | h | ⟨-, -, h⟩
  · obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inl (nonempty_quotCenter_equiv_statedProj_statedSp e)))
  · obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl (nonempty_quotCenter_equiv_psl2 e))))
  · obtain ⟨e⟩ := h
    exact Or.inl (nonempty_quotCenter_equiv_psl2 e)
  · obtain ⟨e⟩ := h
    obtain ⟨e₁⟩ := nonempty_quotCenter_equiv_psl2 e
    obtain ⟨e₂⟩ := SectionRank.Ccomm.projective_five_alternating
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₁.trans e₂⟩))))
  · obtain ⟨e⟩ := h
    obtain ⟨e₁⟩ := nonempty_quotCenter_equiv_psl2 e
    obtain ⟨e₂⟩ := nonempty_psl2_nine_equiv_alt_six
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₁.trans e₂⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
