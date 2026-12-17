module

public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.LocalAnalysis.ComponentClassification.Helpers
public import CFSG.Assembly.Subnormal
import CFSG.Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.Fischer.Classification.Recognition

open CFSG.Open
open scoped commutatorElement Pointwise

@[expose] def fischerComponentOrders : Set ℕ :=
  {9196830720, 64561751654400, 4089470473293004800}

variable {G H : Type*} [Group G] [Group H]

theorem isQuasisimple_map_mulEquiv (φ : G ≃* H) {K : Subgroup G} (hK : Open.IsQuasisimple K) :
    Open.IsQuasisimple (K.map φ.toMonoidHom) := by
  set e : K ≃* K.map φ.toMonoidHom := K.equivMapOfInjective φ.toMonoidHom φ.injective
  obtain ⟨hp, hs⟩ := hK
  have hc : (Subgroup.center K).map (e : K →* K.map φ.toMonoidHom) =
      Subgroup.center (K.map φ.toMonoidHom) := Subgroup.map_center_eq e
  let e' := QuotientGroup.congr _ _ e hc
  refine ⟨?_, e'.symm.isSimpleGroup⟩
  rw [_root_.commutator_def] at hp ⊢
  rw [← Subgroup.map_top_of_surjective (e : K →* K.map φ.toMonoidHom) e.surjective,
    ← Subgroup.map_commutator, hp]

theorem card_quotient_center_map_mulEquiv (φ : G ≃* H) (K : Subgroup G) :
    Nat.card (K.map φ.toMonoidHom ⧸ Subgroup.center (K.map φ.toMonoidHom)) =
      Nat.card (K ⧸ Subgroup.center K) := by
  set e : K ≃* K.map φ.toMonoidHom := K.equivMapOfInjective φ.toMonoidHom φ.injective
  have hc : (Subgroup.center K).map (e : K →* K.map φ.toMonoidHom) =
      Subgroup.center (K.map φ.toMonoidHom) := Subgroup.map_center_eq e
  exact (Nat.card_congr (QuotientGroup.congr _ _ e hc).toEquiv).symm

section Components

variable {X : Type*} [Group X]

theorem localCores_isQuasisimple {Q : Type*} [Group Q] (hQ : Open.IsQuasisimple Q) :
    CFSG.IsQuasisimple Q :=
  ⟨⟨hQ.1⟩, hQ.2, ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian Q hQ⟩

theorem IsSubnormal.eq_or_le_center {A B : Subgroup X} (h : IsSubnormal A B)
    (hB : Open.IsQuasisimple B) : A = B ∨ A ≤ (Subgroup.center B).map B.subtype := by
  induction h with
  | refl A => exact Or.inl rfl
  | step hAM hn _ ih =>
    rename_i A M
    rcases ih hB with hMB | hM
    · subst hMB
      rcases CFSG.LocalCores.quasisimple_normal_subgroups (localCores_isQuasisimple hB) hn with
        h | h
      · exact Or.inl (le_antisymm hAM (Subgroup.subgroupOf_eq_top.mp h))
      · refine Or.inr fun x hx => ⟨⟨x, hAM hx⟩, h ?_, rfl⟩
        exact hx
    · exact Or.inr (hAM.trans hM)

theorem IsComponentOf.eq_of_isQuasisimple {K C : Subgroup X} (h : IsComponentOf K C)
    (hC : Open.IsQuasisimple C) : K = C := by
  rcases IsSubnormal.eq_or_le_center h.2.1 hC with h' | h'
  · exact h'
  · refine (HardMathSupport.Solomon.UniquenessMaximal.not_isQuasisimple_of_le_comm h.2.2 (A := (Subgroup.center C).map C.subtype)
      ?_ h').elim
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha b).symm

theorem IsQuasisimple.le_commutator {K : Subgroup X} (hK : Open.IsQuasisimple K) :
    K ≤ ⁅K, K⁆ := by
  have h := congrArg (Subgroup.map K.subtype) hK.1
  rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  intro x hx
  rw [h]
  exact hx

theorem IsComponentOf.eq_of_sup_zpowers {K C L : Subgroup X} {d : X} (h : IsComponentOf K C)
    (hC : C = Subgroup.zpowers d ⊔ L)
    (hdL : Subgroup.zpowers d ≤ Subgroup.centralizer (L : Set X)) (hL : Open.IsQuasisimple L) :
    K = L := by
  have hLC : L ≤ C := hC ▸ le_sup_right
  have hdec : ∀ x ∈ C, ∃ z ∈ Subgroup.zpowers d, ∃ l ∈ L, z * l = x := by
    intro x hx
    rw [hC] at hx
    have hx' : x ∈ ((Subgroup.zpowers d : Set X) * (L : Set X)) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right _ _
        (hdL.trans (Subgroup.centralizer_le_normalizer _))]
      exact hx
    obtain ⟨z, hz, l, hl, rfl⟩ := hx'
    exact ⟨z, hz, l, hl, rfl⟩
  have hcomm : ∀ z ∈ Subgroup.zpowers d, ∀ l ∈ L, Commute z l := fun z hz l hl =>
    (Subgroup.mem_centralizer_iff.mp (hdL hz) l hl).symm
  have hzz : ∀ z₁ ∈ Subgroup.zpowers d, ∀ z₂ ∈ Subgroup.zpowers d, Commute z₁ z₂ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Commute.zpow_zpow_self d i j
  have hCC : ∀ a ∈ C, ∀ b ∈ C, ⁅a, b⁆ ∈ L := by
    intro a ha b hb
    obtain ⟨z₁, hz₁, l₁, hl₁, rfl⟩ := hdec a ha
    obtain ⟨z₂, hz₂, l₂, hl₂, rfl⟩ := hdec b hb
    rw [commutatorElement_mul_mul_of_commute (hcomm _ hz₁ _ hl₁) (hcomm _ hz₁ _ hl₂)
      (hcomm _ hz₂ _ hl₁) (hcomm _ hz₂ _ hl₂) (hzz _ hz₁ _ hz₂)]
    rw [commutatorElement_def]
    exact L.mul_mem (L.mul_mem (L.mul_mem hl₁ hl₂) (L.inv_mem hl₁)) (L.inv_mem hl₂)
  have hKL : K ≤ L := by
    refine (IsQuasisimple.le_commutator h.2.2).trans ?_
    rw [Subgroup.commutator_le]
    intro a ha b hb
    exact hCC a (h.1 ha) b (h.1 hb)
  have hLn : (L.subgroupOf C).Normal := by
    rw [Subgroup.normal_subgroupOf_iff hLC]
    intro l g hl hg
    obtain ⟨z, hz, l', hl', rfl⟩ := hdec g hg
    have : z * l' * l * (z * l')⁻¹ = l' * l * l'⁻¹ := by
      rw [mul_inv_rev, show z * l' * l * (l'⁻¹ * z⁻¹) = z * (l' * l * l'⁻¹) * z⁻¹ by group,
        ((hcomm z hz _ hl').mul_right (hcomm z hz _ hl) |>.mul_right
          (hcomm z hz _ hl').inv_right).eq, mul_inv_cancel_right]
    rw [this]
    exact L.mul_mem (L.mul_mem hl' hl) (L.inv_mem hl')
  have hsub : IsSubnormal K L := by
    have := RankThree.PartTwo.Sec20.SimsStep2053.isSubnormal_inf_normal h.2.1 hLC hLn
    rwa [inf_eq_left.mpr hKL] at this
  rcases IsSubnormal.eq_or_le_center hsub hL with h' | h'
  · exact h'
  · refine (HardMathSupport.Solomon.UniquenessMaximal.not_isQuasisimple_of_le_comm h.2.2 (A := (Subgroup.center L).map L.subtype)
      ?_ h').elim
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha b).symm

end Components

end CFSG.Fischer.Classification.Recognition
