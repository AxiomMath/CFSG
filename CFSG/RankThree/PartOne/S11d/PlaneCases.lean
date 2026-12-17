module

public import CFSG.RankThree.PartOne.S11d.OutAbstract
public import CFSG.RankThree.PartOne.S11c.Sec66TDefs
import CFSG.Shared.RankThree.PartOne.S11c.Sec66TDefs

public section

namespace CFSG.RankThree.PartOne

open Subgroup CFSG CFSG.Blueprint
open CFSG.Assembly.LowTwoRank (StatedLieTag StatedLieAdmissible StatedClassicalModel)
open CFSG.RankThree.PartOne.Sec66T (LocalRankLeTwo LocalRankAut innerAut PlaneT)

namespace PlaneCases

theorem outPNice_of_not_dvd_outer {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    (h : ¬ p ∣ Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer X)) :
    OutStructure.OutPNice p X := by
  refine ⟨⊤, ⊤, le_top, ?_, fun _ _ => trivial, fun _ _ _ => trivial,
    fun α _ β _ _ _ => Or.inl ⟨0, trivial⟩⟩
  intro δ _ k hk
  have h1 : (QuotientGroup.mk δ :
      CFSG.ComponentClassification.OuterAutomorphisms.Outer X) ^ (p ^ k) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hk
  have hd1 : orderOf (QuotientGroup.mk δ :
      CFSG.ComponentClassification.OuterAutomorphisms.Outer X) ∣ p ^ k :=
    orderOf_dvd_of_pow_eq_one h1
  have hd2 : orderOf (QuotientGroup.mk δ :
      CFSG.ComponentClassification.OuterAutomorphisms.Outer X) ∣
        Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer X) :=
    orderOf_dvd_natCard _
  have hcop : Nat.Coprime (p ^ k)
      (Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer X)) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have h2 := Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
  exact (QuotientGroup.eq_one_iff δ).mp (orderOf_eq_one_iff.mp h2)

theorem planeT_of_outPChain {T : Type} [Group T] [Finite T] {p : ℕ} (hp : p.Prime)
    (h : OutStructure.OutPChain p T) : PlaneT p T :=
  fun _ E hE hcard hEinn _ => no_plane_of_outPChain hp h E hE hcard hEinn

theorem catalog_cases {T : Type} [Group T] (hT : Catalog T) :
    (∃ q : ℕ, q.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod q))) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
      (∃ (t : StatedLieTag) (n ℓ f : ℕ), StatedLieAdmissible t n ℓ f ∧ LieModel T t n ℓ f) ∨
      NativeSporadic.SporadicRep T := by
  rcases hT with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨t, n, ℓ, f, hmodel⟩ := h
    refine Or.inr (Or.inr (Or.inl ⟨t, n, ℓ, f, hmodel.1, Or.inl ⟨?_, hmodel⟩⟩))
    have h2 := hmodel.2
    cases t <;> first | exact h2.elim | simp [classicalTags]
  · rcases h with ⟨t, ℓ, f, ht, hmodel⟩ | ⟨t, ℓ, f, ht, hmodel⟩ | ⟨ℓ, f, hmodel⟩
    · exact Or.inr (Or.inr (Or.inl ⟨t, 0, ℓ, f, hmodel.1, Or.inr (Or.inl ⟨rfl, ht, hmodel⟩)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t, 0, ℓ, f, hmodel.1,
        Or.inr (Or.inr (Or.inl ⟨rfl, ht, hmodel⟩))⟩))
    · have hmodel' := hmodel
      obtain ⟨hℓ, a, ha, K, _, _, hf, -, -⟩ := hmodel'
      refine Or.inr (Or.inr (Or.inl ⟨.twistedB2, 0, ℓ, f, ⟨?_, ?_, rfl, hℓ, ⟨a, hf⟩, ?_⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hmodel⟩))⟩))
      · rw [hℓ]
        exact Nat.prime_two
      · omega
      · omega
  · exact Or.inr (Or.inr (Or.inr h))

end PlaneCases

end CFSG.RankThree.PartOne
