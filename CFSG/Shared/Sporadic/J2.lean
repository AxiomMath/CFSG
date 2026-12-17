module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Sporadic.J2

namespace CFSG.RankThree.PartTwo.Sec13.RonanStep131b

public theorem j2_center_eq_bot :
    Subgroup.center CFSG.Blueprint.NativeSporadic.J2 = ⊥ := by
  have : Finite CFSG.Blueprint.NativeSporadic.J2 := CFSG.Sporadic.J2.fam_j2_simplicity.1
  have hsimple : IsSimpleGroup CFSG.Blueprint.NativeSporadic.J2 :=
    CFSG.Sporadic.J2.isSimpleGroup_J2
  have hcard : Nat.card CFSG.Blueprint.NativeSporadic.J2 = 604800 := CFSG.Sporadic.J2.card_J2
  rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center CFSG.Blueprint.NativeSporadic.J2)
    with h | h
  · exact h
  · exfalso
    have hcomm : ∀ a b : CFSG.Blueprint.NativeSporadic.J2, a * b = b * a := by
      intro a b
      have hb : b ∈ Subgroup.center CFSG.Blueprint.NativeSporadic.J2 := by
        rw [h]
        exact Subgroup.mem_top b
      exact Subgroup.mem_center_iff.1 hb a
    have : IsMulCommutative CFSG.Blueprint.NativeSporadic.J2 := ⟨⟨hcomm⟩⟩
    have hp := Group.is_simple_iff_prime_card.1 hsimple
    rw [hcard] at hp
    exact absurd hp (by norm_num)

end CFSG.RankThree.PartTwo.Sec13.RonanStep131b
