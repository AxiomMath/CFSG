module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.MsidePrelim.Factor81
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.MsidePrelim.SylowPermute
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.GroupTheory.ElementaryAbelianTransport

public section

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound

open CFSG.Open CFSG.AGLEmbeddingD2.Tits.MsidePrelim

variable {G : Type*} [Group G] [Finite G]

theorem false_of_E81_small_factor {W E A' U : Subgroup G} (hEW : E ≤ W)
    (hEel : IsElemAbelian 3 E) (hEc : Nat.card E = 81) (hA'W : A' ≤ W) (hUW : U ≤ W)
    (hA3 : Nat.card A' ≤ 3) (hU9 : ¬ IsCyclic U → Nat.card U ≤ 9)
    (hfac : ∀ w ∈ W, ∃ a ∈ A', ∃ u ∈ U, w = a * u) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hWle : Nat.card W ≤ Nat.card A' * Nat.card U := by
    let f : A' × U → W := fun p => ⟨(p.1 : G) * (p.2 : G), W.mul_mem (hA'W p.1.2) (hUW p.2.2)⟩
    have hsurj : Function.Surjective f := by
      intro w
      obtain ⟨a, ha, u, hu, hw⟩ := hfac w w.2
      exact ⟨(⟨a, ha⟩, ⟨u, hu⟩), Subtype.ext hw.symm⟩
    have := Nat.card_le_card_of_surjective f hsurj
    simpa [Nat.card_prod] using this
  have hEWle : Nat.card E ≤ Nat.card W := Subgroup.card_le_of_le hEW
  have hUpos : 0 < Nat.card U := Nat.card_pos
  by_cases hcyc : IsCyclic U
  · have hEU : Nat.card (E ⊓ U : Subgroup G) ≤ 3 := by
      have hcyc' : IsCyclic (E ⊓ U : Subgroup G) := Subgroup.isCyclic_of_le inf_le_right
      exact card_le_of_isElemAbelian_of_isCyclic (IsElemAbelian.mono hEel inf_le_left) hcyc'
    have hP := card_mul_card_le_card_mul_card_inf hEW hUW
    rw [hEc] at hP
    have h1 : Nat.card W * Nat.card (E ⊓ U : Subgroup G) ≤ Nat.card W * 3 :=
      Nat.mul_le_mul_left _ hEU
    have h2 : Nat.card W ≤ 3 * Nat.card U := hWle.trans (Nat.mul_le_mul_right _ hA3)
    nlinarith
  · have hU9' := hU9 hcyc
    have : Nat.card W ≤ 3 * 9 := hWle.trans (Nat.mul_le_mul hA3 hU9')
    omega

end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound
