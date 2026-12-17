module

public import CFSG.Blueprint.Catalog

public section

namespace CFSG.Timmesfeld

open CFSG.Blueprint CFSG.Assembly.LowTwoRank

@[expose] def Outcome (G : Type) [Group G] : Prop :=
  (∃ n f : ℕ, 3 ≤ n ∧ 1 ≤ f ∧ LieModel G .PSL n 2 f) ∨
  (∃ n f : ℕ, 3 ≤ n ∧ 1 ≤ f ∧ LieModel G .PSp n 2 f) ∨
  (∃ n f : ℕ, 4 ≤ n ∧ 1 ≤ f ∧ (LieModel G .POmegaPlus n 2 f ∨ LieModel G .POmegaMinus n 2 f)) ∨
  (∃ f : ℕ, 2 ≤ f ∧ LieModel G .G2 0 2 f) ∨
  (∃ f : ℕ, 1 ≤ f ∧ ∃ t ∈ ({.trialityD4, .F4, .E6, .twistedE6, .E7, .E8} : Finset StatedLieTag),
      LieModel G t 0 2 f) ∨
  LieModel G .PSU 3 3 1 ∨ Nonempty (G ≃* alternatingGroup (Fin 6)) ∨
    NativeSporadic.IsSporadic G .J2

end CFSG.Timmesfeld

end

namespace CFSG.RankThree.GF2n.Smith81

public theorem timmesfeldOutcome_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : Timmesfeld.Outcome X) : Timmesfeld.Outcome Y := by
  unfold Timmesfeld.Outcome at h ⊢
  rcases h with ⟨n, f, h1, h2, hL⟩ | ⟨n, f, h1, h2, hL⟩ | ⟨n, f, h1, h2, hL | hL⟩ |
      ⟨f, h1, hL⟩ | ⟨f, h1, t, ht, hL⟩ | hL | hL | hL
  · exact Or.inl ⟨n, f, h1, h2, CFSG.Blueprint.LieModel.of_mulEquiv e hL⟩
  · exact Or.inr (Or.inl ⟨n, f, h1, h2, CFSG.Blueprint.LieModel.of_mulEquiv e hL⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, f, h1, h2,
      Or.inl (CFSG.Blueprint.LieModel.of_mulEquiv e hL)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨n, f, h1, h2,
      Or.inr (CFSG.Blueprint.LieModel.of_mulEquiv e hL)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, h1, CFSG.Blueprint.LieModel.of_mulEquiv e hL⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨f, h1, t, ht, CFSG.Blueprint.LieModel.of_mulEquiv e hL⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (CFSG.Blueprint.LieModel.of_mulEquiv e hL))))))
  · obtain ⟨hL'⟩ := hL
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans hL'⟩))))))
  · obtain ⟨hL'⟩ := hL
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans hL'⟩))))))

end CFSG.RankThree.GF2n.Smith81
