module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.H248Facts

public section

namespace CFSG.LocalAnalysis.GLTheoremA.H248

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4

theorem isChevSimple_of_mulEquiv {S T : Type} [Group S] [Group T] (e : S ≃* T) (q : ℕ)
    (h : IsChevSimple q T) : IsChevSimple q S := by
  unfold IsChevSimple at h ⊢
  rcases h with h | h
  · exact Or.inl (GLTheoremB.MovingAround.Lemma1315b.catalogIs_of_equiv e h)
  · exact Or.inr (GLTheoremB.MovingAround.Lemma1315b.catalogIs_of_equiv e h)

theorem catRankOneGroup_of_mulEquiv {S T : Type} [Group S] [Group T] (e : S ≃* T) (q : ℕ)
    (h : CatRankOneGroup q T) : CatRankOneGroup q S :=
  GLTheoremB.MovingAround.Lemma1315b.catalogIs_of_equiv e h

theorem isU3Shape_of_mulEquiv {S T : Type} [Group S] [Group T] (e : S ≃* T) (p q : ℕ)
    (h : IsU3Shape p q T) : IsU3Shape p q S := by
  obtain ⟨Q, hQp, hdvd, hT⟩ := h
  exact ⟨Q, hQp, hdvd, GLTheoremB.MovingAround.Lemma1315b.catalogIs_of_equiv e hT⟩

theorem le_pRank_of_elemAbelian {H : Type} [Group H] [Finite H] {p k : ℕ} (hp : 2 ≤ p)
    {H0 E : Subgroup H} (hE0 : E ≤ H0) (hE : CFSG.Open.IsElemAbelian p E)
    (hcard : Nat.card E = p ^ k) : k ≤ CFSG.Open.pRank p H0 := by
  unfold CFSG.Open.pRank
  have hbdd : BddAbove {k : ℕ | ∃ E : Subgroup H, E ≤ H0 ∧ CFSG.Open.IsElemAbelian p E ∧
      Nat.card E = p ^ k} := by
    refine ⟨Nat.card H, ?_⟩
    rintro m ⟨E', -, -, hE'⟩
    have h1 : Nat.card E' ≤ Nat.card H := Subgroup.card_le_card_group E'
    have h2 : m < p ^ m := Nat.lt_pow_self (by omega)
    have h3 : p ^ m ≤ Nat.card H := by
      rw [← hE']; exact h1
    omega
  exact le_csSup hbdd ⟨E, hE0, hE, hcard⟩

theorem pRank_le_of_mulEquiv {A B : Type} [Group A] [Finite A] [Group B] [Finite B] (e : A ≃* B)
    (p : ℕ) (hp : 2 ≤ p) : CFSG.Open.pRank p (⊤ : Subgroup A) ≤ CFSG.Open.pRank p (⊤ : Subgroup B) := by
  refine csSup_le' ?_
  rintro k ⟨E, -, hE, hcard⟩
  have hinj : Function.Injective (e.toMonoidHom) := e.injective
  have hEm : CFSG.Open.IsElemAbelian p (E.map e.toMonoidHom) := isElemAbelian_map _ hinj hE
  have hcardm : Nat.card (E.map e.toMonoidHom) = p ^ k := by
    rw [← hcard]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective E _ hinj).toEquiv).symm
  exact le_pRank_of_elemAbelian hp le_top hEm hcardm

theorem pRank_eq_of_mulEquiv {A B : Type} [Group A] [Finite A] [Group B] [Finite B] (e : A ≃* B)
    (p : ℕ) (hp : 2 ≤ p) :
    CFSG.Open.pRank p (⊤ : Subgroup A) = CFSG.Open.pRank p (⊤ : Subgroup B) :=
  le_antisymm (pRank_le_of_mulEquiv e p hp) (pRank_le_of_mulEquiv e.symm p hp)

theorem isKGroup_subgroup {G : Type} [Group G] (X K : Subgroup G) (hKX : K ≤ X)
    (hX : CFSG.Open.IsKGroup ↥X) : CFSG.Open.IsKGroup ↥K := by
  unfold CFSG.Open.IsKGroup at hX ⊢
  exact CFSG.KCore.KGroupNonab.of_mulEquiv isoInvariant_isCatalogGroup
    (CFSG.KCore.KGroupNonab.subgroup isoInvariant_isCatalogGroup hX (K.subgroupOf X))
    (Subgroup.subgroupOfEquivOfLe hKX).symm

end CFSG.LocalAnalysis.GLTheoremA.H248
