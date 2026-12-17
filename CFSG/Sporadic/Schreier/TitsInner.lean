module

public import CFSG.Sporadic.Schreier.TitsAutD
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.SuzukiOuterOdd
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeModel
public import CFSG.Sporadic.Schreier.TitsOuter

public noncomputable section

namespace CFSG.Sporadic.Schreier.Tits

open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.UnbalancedCatalog
  (large_Ree_model_field_outer_group_and_inner_involutions)

theorem titsD_mem_inner_of_sq_eq_one
    {α : MulAut titsD} (hα : α ^ 2 = 1) : α ∈ inner titsD := by
  obtain ⟨a, rfl⟩ := titsConj_surjective α
  have ha : (a : Equiv.Perm (Fin 1755)) ^ 2 = 1 := by
    have : a ^ 2 = 1 := titsConj_injective (by rw [map_pow, hα, map_one])
    exact congrArg Subtype.val this
  have haD : (a : Equiv.Perm (Fin 1755)) ∈ titsD := by
    by_cases h1 : (a : Equiv.Perm (Fin 1755)) = 1
    · rw [h1]
      exact one_mem _
    · exact titsA_involution_mem_D a.2 (orderOf_eq_prime ha h1)
  rw [← map_titsConj_titsD]
  exact ⟨a, haD, rfl⟩

theorem CLS_Suzuki_large_Ree_Tits_involutions_inner
    (L : Type) [Group L] (f : ℕ)
    (h : CFSG.Blueprint.SuzukiModel L 2 f ∨ CFSG.Blueprint.ReeTitsModel L .twistedF4 2 f ∨
      CFSG.Blueprint.ReeTitsModel L .Tits 2 1) :
    ∀ α : MulAut L, α ^ 2 = 1 → α ∈ inner L := by
  intro α hα
  rcases h with h | h | h
  · obtain ⟨-, a, ha, K, _, _, hf, hK, ⟨e⟩⟩ := h
    have hodd := CFSG.ProperTwoGeneratedCore.HighRankPair.odd_card_outer_suzukiGroup ha
      (hK.trans (by rw [hf]))
    exact ComponentClassification.UnbalancedCatalog.mem_inner_of_sq_eq_one_of_odd
      (by rwa [Nat.card_congr (equivalence e).toEquiv]) hα
  · exact (large_Ree_model_field_outer_group_and_inner_involutions L 2 f h).2.2.2.2.2.1 α hα
  · obtain ⟨e⟩ := titsModelEquiv L 2 1 h
    exact ComponentClassification.GSThmB.CF23I.mem_inner_of_congr e (titsD_mem_inner_of_sq_eq_one (by rw [← map_pow, hα, map_one]))

end CFSG.Sporadic.Schreier.Tits

end

namespace CFSG.EvenSporadicStandard.M24Std.KForm.Mod
open Subgroup
open CFSG
open CFSG.Blueprint
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem z2s6_even_twistedF4 {S : Type} [Group S] {n f : ℕ}
    (_hadm : StatedLieAdmissible .twistedF4 n 2 f) (hm : LieModel S .twistedF4 n 2 f)
    {σ : MulAut S} (hσ : orderOf σ = 2) (hout : σ ∉ (MulAut.conj : S →* MulAut S).range) :
    False := by
  have hsq : σ ^ 2 = 1 := hσ ▸ pow_orderOf_eq_one σ
  refine hout (Sporadic.Schreier.Tits.CLS_Suzuki_large_Ree_Tits_involutions_inner S f
    (Or.inr (Or.inl ?_)) σ hsq)
  rcases hm with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩ | ⟨-, ht, -⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact h
  · exact absurd ht (by decide)

end CFSG.EvenSporadicStandard.M24Std.KForm.Mod

namespace CFSG.EvenSporadicStandard.M24Std.KForm.Mod
open Subgroup
open CFSG
open CFSG.Blueprint
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem z2s6_even_twistedB2 {S : Type} [Group S] {n f : ℕ}
    (_hadm : StatedLieAdmissible .twistedB2 n 2 f) (hm : LieModel S .twistedB2 n 2 f)
    {σ : MulAut S} (hσ : orderOf σ = 2) (hout : σ ∉ (MulAut.conj : S →* MulAut S).range) :
    False := by
  have hsq : σ ^ 2 = 1 := hσ ▸ pow_orderOf_eq_one σ
  refine hout (Sporadic.Schreier.Tits.CLS_Suzuki_large_Ree_Tits_involutions_inner S f
    (Or.inl ?_) σ hsq)
  rcases hm with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact h

end CFSG.EvenSporadicStandard.M24Std.KForm.Mod

namespace CFSG.EvenSporadicStandard.M24Std.KForm.Mod
open Subgroup
open CFSG
open CFSG.Blueprint
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem z2s6_even_Tits {S : Type} [Group S] {n f : ℕ}
    (hadm : StatedLieAdmissible .Tits n 2 f) (hm : LieModel S .Tits n 2 f)
    {σ : MulAut S} (hσ : orderOf σ = 2) (hout : σ ∉ (MulAut.conj : S →* MulAut S).range) :
    False := by
  have hsq : σ ^ 2 = 1 := hσ ▸ pow_orderOf_eq_one σ
  obtain rfl : f = 1 := hadm.2.2.2.2
  refine hout (Sporadic.Schreier.Tits.CLS_Suzuki_large_Ree_Tits_involutions_inner S 1
    (Or.inr (Or.inr ?_)) σ hsq)
  rcases hm with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩ | ⟨-, ht, -⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact h
  · exact absurd ht (by decide)

end CFSG.EvenSporadicStandard.M24Std.KForm.Mod
