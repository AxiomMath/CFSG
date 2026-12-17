module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveRest
import CFSG.LocalAnalysis.StandardType.GGSecFiveOrthWeylOrdD
import CFSG.Shared.LocalAnalysis.StandardType.GGCoxeterLabelCLLFaithful

public section

namespace CFSG.StandardType

theorem ggF4Orig_card_weylOfType_F4
    {G : Type} [Group G] {p : ℕ} {Bs : Subgroup G} {A : Subgroup (MulAut ↥Bs)}
    (h : GGWeylOfType p CoxeterMatrix.F₄ A) : Nat.card ↥A = 1152 := by
  obtain ⟨e, -⟩ := h
  rw [← Nat.card_congr e.toEquiv]
  exact OrthF3.ct_oj_card_coxeterF4

theorem ggF4Orig_type_cases
    {G : Type} [Group G] {p : ℕ} {Bs : Subgroup G} {A : Subgroup (MulAut ↥Bs)}
    (h : GGWeylReflectionGroup p A) (hd : Nat.card ↥A ∣ 1152) :
    (∃ n, 1 ≤ n ∧ n ≤ 3 ∧ GGWeylOfType p (CoxeterMatrix.A n) A) ∨
      (∃ n, 2 ≤ n ∧ n ≤ 4 ∧ GGWeylOfType p (CoxeterMatrix.B n) A) ∨
      GGWeylOfType p (ggCoxeterMatrixD 4) A ∨ GGWeylOfType p CoxeterMatrix.F₄ A ∨
      GGWeylOfType p CoxeterMatrix.G₂ A := by
  have h5 : ¬ (5 ∣ 1152) := by norm_num
  rcases ggWeylReflectionGroup_cases h with ⟨n, hn, hT⟩ | ⟨n, hn, hT⟩ | ⟨n, hn, hT⟩ | hT | hT |
    hT | hT | hT
  · refine Or.inl ⟨n, hn, ?_, hT⟩
    by_contra hlt
    have hcard := ggWeylOfType_A_card hT
    rw [hcard] at hd
    have h5d : 5 ∣ (n + 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    exact h5 (h5d.trans hd)
  · refine Or.inr (Or.inl ⟨n, hn, ?_, hT⟩)
    by_contra hlt
    obtain ⟨e, -⟩ := hT
    have hcard : Nat.card ↥A = 2 ^ n * n.factorial := by
      rw [← Nat.card_congr e.toEquiv]
      exact le_antisymm (card_coxeterB_le n) (CFSG.StandardType.SpFrame.card_coxeterB_ge n hn)
    rw [hcard] at hd
    have h5d : 5 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    exact h5 ((h5d.trans (Dvd.intro_left _ rfl)).trans hd)
  · obtain ⟨e, he⟩ := hT
    by_cases hn4 : n = 4
    · subst hn4
      exact Or.inr (Or.inr (Or.inl ⟨e, he⟩))
    · exfalso
      have hcard : Nat.card ↥A = 2 ^ (n - 1) * n.factorial := by
        rw [← Nat.card_congr e.toEquiv]
        exact CFSG.StandardType.OrthF3.card_coxeterD_eq n hn
      rw [hcard] at hd
      have h5d : 5 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
      exact h5 ((h5d.trans (Dvd.intro_left _ rfl)).trans hd)
  · exfalso
    obtain ⟨e, -⟩ := hT
    have hcard : Nat.card ↥A = 51840 := by
      rw [← Nat.card_congr e.toEquiv, OrthF3.ct_od2_card_coxeterE6]
    rw [hcard] at hd
    norm_num at hd
  · exfalso
    obtain ⟨e, -⟩ := hT
    have hcard : Nat.card ↥A = 2903040 := by
      rw [← Nat.card_congr e.toEquiv, OrthF3.ct_od2_card_coxeterE7]
    rw [hcard] at hd
    norm_num at hd
  · exfalso
    obtain ⟨e, -⟩ := hT
    have hcard : Nat.card ↥A = 696729600 := by
      rw [← Nat.card_congr e.toEquiv, OrthF3.ct_od2_card_coxeterE8]
    rw [hcard] at hd
    norm_num at hd
  · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hT)))

end CFSG.StandardType

end
