module

public import CFSG.Assembly.DichotomyDefs
import CFSG.Assembly.InvolutionGraph
import CFSG.Milestones.CLS_component_free_involution_odd_cores_trivial
import CFSG.Milestones.CLS_involution_centralizers_characteristic_two_transfer

public section

namespace CFSG.Assembly
namespace Dichotomy

theorem involutionGraph_disconnected_iff_stronglyEmbedded (G : Type) [Group G] [Finite G]
    (_heven : Even (Nat.card G)) :
    ¬ (involutionGraph G).Preconnected ↔ ∃ M : Subgroup G, dichotomyStronglyEmbedded M := by
  constructor
  · intro hdisc
    obtain ⟨u, v, huv⟩ : ∃ u v, ¬ (involutionGraph G).Reachable u v := by
      simpa [SimpleGraph.Preconnected] using hdisc
    let Δ := (involutionGraph G).connectedComponentMk u
    let M : Subgroup G :=
      { carrier := {g | (fun t => g⁻¹ * t * g) '' InvolutionGraph.compSet Δ =
          InvolutionGraph.compSet Δ}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at *
          have : (fun t => (a * b)⁻¹ * t * (a * b)) =
              (fun t => b⁻¹ * t * b) ∘ (fun t => a⁻¹ * t * a) := by
            funext t; simp [mul_assoc]
          rw [this, Set.image_comp, ha, hb]
        inv_mem' := by
          intro g hg
          simp only [Set.mem_ofPred_eq] at *
          conv_lhs => rw [← hg]
          rw [Set.image_image]
          simp [mul_assoc] }
    have hne : (involutionGraph G).connectedComponentMk v ≠ Δ := fun h =>
      huv (SimpleGraph.ConnectedComponent.exact h.symm)
    exact ⟨M, InvolutionGraph.stronglyEmbedded_of_ne (fun _ => Iff.rfl) hne⟩
  · rintro ⟨M, hM⟩
    exact InvolutionGraph.not_preconnected_of_stronglyEmbedded M hM

theorem even_card_of_three_le_twoRank (G : Type) [Group G] [Finite G]
    (hrank : 3 ≤ twoRank G) : Even (Nat.card G) := by
  have hpos : 0 < twoRank G := by omega
  obtain ⟨k, ⟨E, -, -, hE⟩, hk⟩ := exists_lt_of_lt_csSup' hpos
  rw [even_iff_two_dvd]
  have h2 : 2 ∣ Nat.card E := by rw [hE]; exact dvd_pow_self 2 hk.ne'
  exact h2.trans (Subgroup.card_subgroup_dvd_card E)

end Dichotomy

open Dichotomy in
theorem component_dichotomy (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (hrank : 3 ≤ twoRank G)
    (hconn : (involutionGraph G).Connected) : IsComponentType G ∨ IsCharTwoType G := by
  by_cases hcomp : IsComponentType G
  · exact Or.inl hcomp
  right
  have heven := even_card_of_three_le_twoRank G hrank
  have hse : ∀ M : Subgroup G, ¬ dichotomyStronglyEmbedded M := fun M hM =>
    (involutionGraph_disconnected_iff_stronglyEmbedded G heven).2 ⟨M, hM⟩ hconn.preconnected
  refine Milestones.cls_involution_centralizers_characteristic_two_transfer G fun t ht => ?_
  exact (Milestones.cls_component_free_centralizer_quotient_characteristic_two G hcomp t ht).2
    (Dichotomy.oddCore_centralizer_eq_bot_of_componentFree G hnonab hrank hcomp hse t ht)

end CFSG.Assembly
