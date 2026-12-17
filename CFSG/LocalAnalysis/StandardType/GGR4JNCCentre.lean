module

public import CFSG.LocalAnalysis.StandardType.GGR4JMeetKGDefs
public import CFSG.LocalAnalysis.StandardType.GGR4JMeetDecomp
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.Shared.LocalAnalysis.StandardType.GGNbrTableForms_2

public section

namespace CFSG.StandardType

open CFSG.Assembly TableB

theorem ggR4J_center_coprime_tw (hZk : GGCentreTrivialTwKnown) {G : Type} [Group G] [Finite G]
    {J : Subgroup G} (hJperf : commutator ↥J = ⊤) {f : ℕ}
    (hlab : (3 ∣ 2 ^ f - 1 ∧ GGHasLabel ⟨.twA, 5, f⟩ (↥J ⧸ Subgroup.center ↥J)) ∨
      (3 ∣ 2 ^ f + 1 ∧ GGHasLabel ⟨.A, 5, f⟩ (↥J ⧸ Subgroup.center ↥J)) ∨
      GGHasLabel ⟨.twD, 4, f⟩ (↥J ⧸ Subgroup.center ↥J)) :
    ∀ g ∈ Subgroup.center ↥J, Nat.Coprime 3 (orderOf g) := by
  have hbot : Subgroup.center ↥J = ⊥ := by
    rcases hlab with ⟨h3, hA⟩ | ⟨h3, hA⟩ | hA
    · exact ncc_center_bot ((hZk f (ncd_one_le_of_hasLabel_twA hA)).1 h3) hJperf hA
    · exact ncc_center_bot ((hZk f (ncd_one_le_of_hasLabel_A hA)).2.1 h3) hJperf hA
    · exact ncc_center_bot ((hZk f (ncd_one_le_of_hasLabel_twD hA)).2.2) hJperf hA
  intro g hg
  rw [hbot, Subgroup.mem_bot] at hg
  rw [hg, orderOf_one]
  exact Nat.coprime_one_right 3

end CFSG.StandardType

end
