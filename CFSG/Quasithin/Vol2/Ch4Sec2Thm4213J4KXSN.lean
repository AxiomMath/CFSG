module

public import CFSG.Quasithin.Vol2.Ch4Sec2Thm4213J4KXQS
public import CFSG.Open.QuasithinDefs
import CFSG.Shared.Foundations.Basic

public section

namespace CFSG.Quasithin.H13.Ch4.J4KX

open CFSG.Open

section Subnormal

variable {G : Type} [Group G]

theorem eq_or_le_center_of_isSubnormal {Q B : Subgroup G} (hQ : CFSG.IsQuasisimple ↥Q)
    (h : IsSubnormal B Q) :
    B = Q ∨ B ≤ (Subgroup.center ↥Q).map Q.subtype := by
  induction h with
  | refl H => exact Or.inl rfl
  | @step H M K h1 h2 h3 ih =>
    rcases ih hQ with hM | hM
    · have h2' : (H.subgroupOf K).Normal := hM ▸ h2
      have := h2'
      have hHK : H ≤ K := hM ▸ h1
      rcases LocalAnalysis.UniquenessCase.PartOne.Section8.k89kf_normal_dichotomy hQ (H.subgroupOf K) with hc | htop
      · right
        intro x hx
        have hxK : x ∈ K := hHK hx
        have hy : (⟨x, hxK⟩ : ↥K) ∈ H.subgroupOf K := Subgroup.mem_subgroupOf.mpr hx
        exact Subgroup.mem_map.mpr ⟨⟨x, hxK⟩, hc hy, rfl⟩
      · left
        have hKH : K ≤ H := Subgroup.subgroupOf_eq_top.mp htop
        exact le_antisymm hHK hKH
    · right
      exact h1.trans hM

theorem quasithinIsCComponent_of_normal {X Q : Subgroup G} (hQ : CFSG.IsQuasisimple ↥Q)
    (hQX : Q ≤ X) (hQN : (Q.subgroupOf X).Normal) : quasithinIsCComponent Q X := by
  refine ⟨S152V.ne_bot_of_quasisimple hQ, Subgroup.isPerfect_iff.mp hQ.1,
    IsSubnormal.step hQX hQN (IsSubnormal.refl X), ?_⟩
  intro K hKQ hK1 hKp hsub
  have hKQ' : K ≤ Q := hKQ.le
  have hsub' : IsSubnormal K Q := isSubnormal_sandwich hsub hKQ' hQX
  rcases eq_or_le_center_of_isSubnormal hQ hsub' with h | h
  · exact hKQ.ne h
  · apply hK1
    have hcomm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp (h ha)
      have := Subgroup.mem_center_iff.mp ha' ⟨b, hKQ' hb⟩
      exact congrArg Subtype.val this |>.symm
    have hle : ⁅K, K⁆ ≤ ⊥ := by
      refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
      rw [commutatorElement_def, hcomm a ha b hb]
      simp
    exact hKp.symm.trans (le_bot_iff.mp hle)

end Subnormal

end CFSG.Quasithin.H13.Ch4.J4KX

end
