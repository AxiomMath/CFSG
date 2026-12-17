module

public import CFSG.Quasithin.Recognition.RuTypeNorm2
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Milestones.ASVolI.J2

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_card_inv_Q {G : Type} [Group G] [Finite G] (M : RuDataM G) :
    Nat.card {x : G // x ∈ ruQ M.T ∧ x ^ 2 = 1} = 272 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨l, hl, hne, w, hwl, hwQ, hwC, hw2⟩ := burnsideJ28_exists_w M
  have hI := burnsideJ28_card_I M hwQ hwC hw2
  have hUc := M.toRuData.card_U
  rw [natCard_subtype_eq] at hI ⊢
  have hUc' : (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T).card = 32 := by
    rw [← natCard_subtype_eq]
    exact hUc
  have hsplit : (Finset.univ.filter fun x : G => x ∈ ruQ M.T ∧ x ^ 2 = 1) =
      (Finset.univ.filter fun x : G => x ∈ ruQ M.T ∧ x ∉ ruU M.L M.T ∧ x ^ 2 = 1) ∪
        (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hQ, hx2⟩
      by_cases hU : x ∈ ruU M.L M.T
      · exact Or.inr hU
      · exact Or.inl ⟨hQ, hU, hx2⟩
    · rintro (⟨hQ, -, hx2⟩ | hU)
      · exact ⟨hQ, hx2⟩
      · exact ⟨M.U_le_Q hU, M.U_sq hU⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun x : G => x ∈ ruQ M.T ∧ x ∉ ruU M.L M.T ∧ x ^ 2 = 1)
      (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.1 h2
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hI, hUc']

end CFSG.ASVolI
