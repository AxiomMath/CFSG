module

public import CFSG.Foundations.Basic

public section

namespace CFSG.Quasithin.F918X.AL2

theorem bijective_of_surjective_of_quasisimple {A B : Type*} [Group A] [IsSimpleGroup A]
    [Group B] (hB : CFSG.IsQuasisimple B) (π : A →* B) (hπ : Function.Surjective π) :
    Function.Bijective π := by
  have := LocalCores.isQuasisimple_nontrivial hB
  refine ⟨?_, hπ⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal π.ker with h | h
  · exact (MonoidHom.ker_eq_bot_iff π).mp h
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne (1 : B)
    obtain ⟨a, rfl⟩ := hπ x
    refine hx ?_
    have ha : a ∈ π.ker := by rw [h]; trivial
    exact ha

end CFSG.Quasithin.F918X.AL2
