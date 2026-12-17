module

public import CFSG.LocalAnalysis.ComponentClassification.TwoLayerTransport
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBAlternatingPrime
public import CFSG.GH74.GLS.AssemblyComponents
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.GH74.GLS.TwoThin

open Subgroup CFSG.ComponentClassification CFSG.Open

theorem residual_eq_top_of_isPGroup {Z : Type*} [Group Z] {X : Subgroup Z} (hX : IsPGroup 2 ↥X) :
    TwoResidual.subgroup ↥X = ⊤ :=
  top_unique (TwoResidual.twoSubgroup_le _ (hX.of_equiv Subgroup.topEquiv.symm))

theorem le_of_isPGroup_of_map_le {Z H : Type*} [Group Z] [Finite Z] [Group H] [Finite H]
    (q : Z →* H) (hq : Function.Surjective q) (hodd : Odd (Nat.card q.ker))
    (X S : Subgroup Z) (hX : IsPGroup 2 ↥X) (hS : IsSubnormal S ⊤)
    (himages : X.map q ≤ S.map q) : X ≤ S :=
  le_of_map_le_of_residual q hq hodd X S (residual_eq_top_of_isPGroup hX) hS himages

theorem exists_unique_isTwoComponent {Z : Type*} [Group Z] [Finite Z]
    (hq : CFSG.IsQuasisimple (Z ⧸ pPrimeCore 2 Z)) :
    ∃ Λ : Subgroup Z, TwoComponents.IsTwoComponent Λ ∧
      (∀ Λ' : Subgroup Z, TwoComponents.IsTwoComponent Λ' → Λ' = Λ) ∧
      Λ.map (QuotientGroup.mk' (pPrimeCore 2 Z)) = ⊤ ∧
      ∀ z : Z, (∃ n : ℕ, z ^ (2 ^ n) = 1) → z ∈ Λ := by
  set q := QuotientGroup.mk' (pPrimeCore 2 Z) with hqdef
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hodd : Odd (Nat.card q.ker) := by
    rw [hqdef, QuotientGroup.ker_mk']
    exact Nat.coprime_two_left.mp pPrimeCore_coprime_card
  have hcore : componentClassificationOddCore (Z ⧸ pPrimeCore 2 Z) = ⊥ := by
    rw [← CatalogueBAlternating.primeCore_two_eq_oddCore]
    exact Uniqueness.pPrimeCore_quotient_pPrimeCore Z
  have hqO : CFSG.Open.IsQuasisimple (Z ⧸ pPrimeCore 2 Z) :=
    ⟨hq.1.commutator_eq_top, hq.2.1⟩
  have htopcomp : IsComponentOf (⊤ : Subgroup (Z ⧸ pPrimeCore 2 Z)) ⊤ :=
    ⟨le_top, IsSubnormal.refl _, Open.IsQuasisimple.of_mulEquiv Subgroup.topEquiv hqO⟩
  have htop2 : TwoComponents.IsTwoComponent (⊤ : Subgroup (Z ⧸ pPrimeCore 2 Z)) :=
    TwoLayerTransport.ordinary_isTwoComponent_of_corefree hcore ⊤ htopcomp
  obtain ⟨Λ, hΛ, hmap⟩ := OddKernelTwoComponents.exists_lift q hsurj hodd ⊤ htop2
  refine ⟨Λ, hΛ, ?_, hmap, ?_⟩
  · intro Λ' hΛ'
    have h1 := OddKernelTwoComponents.image q hsurj hodd Λ' hΛ'
    have h2 := TwoComponents.ordinary_of_corefree hcore h1
    have h3 : Λ'.map q = ⊤ := LocalComponents.eq_of_le _ _ h2 htopcomp le_top
    exact OddKernelTwoComponents.lift_unique q hsurj hodd Λ' Λ hΛ' hΛ (by rw [h3, hmap])
  · rintro z ⟨n, hz⟩
    exact (le_of_isPGroup_of_map_le q hsurj hodd (Subgroup.zpowers z) Λ
      (Stage1.Thm3.Sec6.G2Syl.IASL2.isPGroup_zpowers_two hz) hΛ.1 (by rw [hmap]; exact le_top))
      (Subgroup.mem_zpowers z)

end CFSG.GH74.GLS.TwoThin
