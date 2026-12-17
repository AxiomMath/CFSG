module

public import CFSG.GroupTheory.PCore.Defs
public import CFSG.Open.Defs
import CFSG.FeitThompson.OddOrderTheorem

namespace CFSG.Quasithin.A312

public theorem oddCore_isSolvable (X : Type*) [Group X] [Finite X] :
    Group.IsSolvable ↥(CFSG.oddCore X) :=
  CFSG.FeitThompson.isSolvable_of_odd_natCard _ (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X)

end CFSG.Quasithin.A312

namespace CFSG.HardMathSupport.Timmesfeld.ComponentBalance

public theorem table112_T0 : ∀ (L : Type) [Group L] [Finite L], CFSG.Open.IsQuasisimple L →
    CFSG.Open.IsKGroup L → ∃ t : L, orderOf t = 2 := by
  intro L _ _ hq _
  have h2 : 2 ∣ Nat.card L := by
    by_contra h2
    have hodd : Odd (Nat.card L) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact h2
    have := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
    have : IsSimpleGroup (L ⧸ Subgroup.center L) := hq.2
    have : Nontrivial L := (QuotientGroup.mk'_surjective (Subgroup.center L)).nontrivial
    have := Group.IsSolvable.commutator_lt_top_of_nontrivial L
    exact this.ne hq.1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2
  exact ⟨t, ht⟩

end CFSG.HardMathSupport.Timmesfeld.ComponentBalance
