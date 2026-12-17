module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.ComponentClassification.InnerActionOrder

theorem inner_card (G : Type*) [Group G] :
    Nat.card (OuterAutomorphisms.inner G) = Nat.card (G ⧸ Subgroup.center G) := by
  change Nat.card (MulAut.conj : G →* MulAut G).range = _
  rw [← Subgroup.index_ker (MulAut.conj : G →* MulAut G), conj_ker_eq_center, Subgroup.index_eq_card]

theorem image_card {G : Type*} [Group G] (image : Subgroup (MulAut G))
    (hinner : OuterAutomorphisms.inner G ≤ image) :
    Nat.card image = Nat.card (OuterAutomorphisms.inner G) *
      Nat.card (((QuotientGroup.mk' (OuterAutomorphisms.inner G)).comp image.subtype).range) := by
  let quotient := (QuotientGroup.mk' (OuterAutomorphisms.inner G)).comp image.subtype
  have hkernel : quotient.ker = (OuterAutomorphisms.inner G).subgroupOf image := by
    ext automorphism
    exact QuotientGroup.eq_one_iff automorphism.val
  have hkernelCard : Nat.card quotient.ker = Nat.card (OuterAutomorphisms.inner G) := by
    rw [hkernel]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hinner).toEquiv
  have hcard := quotient.ker.card_mul_index
  rw [Subgroup.index_ker, hkernelCard] at hcard
  exact hcard.symm

end CFSG.ComponentClassification.InnerActionOrder

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem s16t3_card_mulAut_dvd_of_outer {S : Type} [Group S] {k : ℕ}
    (hz : Subgroup.center S = ⊥) (hk : Nat.card (Outer S) ∣ k) :
    Nat.card (MulAut S) ∣ k * Nat.card S := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (CFSG.ComponentClassification.OuterAutomorphisms.inner S)
  have hinj := conj_inj_of_center_bot hz
  have hinner : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.inner S) =
      Nat.card S := by
    unfold CFSG.ComponentClassification.OuterAutomorphisms.inner
    exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  rw [h, hinner]
  exact Nat.mul_dvd_mul_right hk _

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
