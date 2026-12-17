module

public import CFSG.OddTranspositions.PartThree.Eleven.OneOne.Hyp
import CFSG.OddTranspositions.SixEight

namespace CFSG.OddTranspositions.PartThree.ElevenOneHyp
variable {G : Type} [Group G] [Finite G] {D : Set G} {hC : HypothesisC D}

public theorem inter_D_centralizer_eq (h : ElevenOneHyp hC) {a : G} (ha1 : a ≠ 1)
    (ha : ∀ x ∈ ({hC.d} : Set G) ∪ DalphaStar D hC.alpha, Commute a x) :
    D ∩ (Subgroup.centralizer ({a} : Set G) : Set G) =
      ({hC.d} : Set G) ∪ DalphaStar D hC.alpha := by
  set X : Subgroup G :=
    Subgroup.closure (D ∩ (Subgroup.centralizer ({a} : Set G) : Set G)) with hXdef
  have hXle : X ≤ Subgroup.centralizer ({a} : Set G) := by
    rw [hXdef]
    exact (Subgroup.closure_le _).mpr (fun x hx => hx.2)
  have hXinter : (X : Set G) ∩ D =
      D ∩ (Subgroup.centralizer ({a} : Set G) : Set G) := by
    ext x
    constructor
    · rintro ⟨hxX, hxD⟩
      exact ⟨hxD, hXle hxX⟩
    · rintro ⟨hxD, hxC⟩
      exact ⟨Subgroup.subset_closure ⟨hxD, hxC⟩, hxD⟩
  have hXclosure : X = Subgroup.closure ((X : Set G) ∩ D) := by
    rw [hXinter, ← hXdef]
  have hdX : hC.d ∈ X := by
    rw [hXdef]
    exact Subgroup.subset_closure
      ⟨hC.hd, Subgroup.mem_centralizer_singleton_iff.mpr (ha hC.d (Or.inl rfl)).symm⟩
  have hEX : hC.E ⊆ (X : Set G) := by
    intro e he
    rw [← hC.DalphaStar_alpha] at he
    rw [hXdef]
    exact Subgroup.subset_closure
      ⟨DalphaStar_subset hC.isBlock_alpha he,
        Subgroup.mem_centralizer_singleton_iff.mpr (ha e (Or.inr he)).symm⟩
  have hproper : X ≠ ⊤ := by
    intro htop
    have hcenter : a ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hgX : g ∈ X := htop.symm ▸ Subgroup.mem_top g
      exact Subgroup.mem_centralizer_singleton_iff.mp (hXle hgX)
    have hbot : Subgroup.center G = ⊥ :=
      h.rad (Subgroup.center G) inferInstance inferInstance
    have : a ∈ (⊥ : Subgroup G) := hbot ▸ hcenter
    exact ha1 (by simpa using this)
  have hsub := inter_D_subset_perp hC hXclosure hdX hEX hproper
  rw [hXinter] at hsub
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have := hsub hx
    nth_rewrite 1 [h.alpha_eq] at this
    exact this
  · rintro x (rfl | hxE)
    · exact ⟨hC.hd, Subgroup.mem_centralizer_singleton_iff.mpr (ha hC.d (Or.inl rfl)).symm⟩
    · exact ⟨DalphaStar_subset hC.isBlock_alpha hxE,
        Subgroup.mem_centralizer_singleton_iff.mpr (ha x (Or.inr hxE)).symm⟩

end CFSG.OddTranspositions.PartThree.ElevenOneHyp
