module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Invariant

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Basic

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

section MinimalNormalInvariant

variable {G A : Type*} [Group G] [Finite G] [Group A] [MulDistribMulAction A G]

/-- Existence of a minimal nontrivial normal `A`-invariant subgroup in a finite nontrivial group. -/
public theorem CFSG.exists_minimal_normal_isInvariant [Nontrivial G] :
    ∃ M : Subgroup G,
      M.Normal ∧ IsInvariant A G M ∧ M ≠ ⊥ ∧
        (∀ K : Subgroup G, K.Normal → IsInvariant A G K → K ≠ ⊥ → K ≤ M → K = M) := by
  classical
  -- Work with the predicate expressing "nontrivial, normal, and invariant".
  let P : ℕ → Prop :=
    fun n =>
      ∃ K : Subgroup G, K.Normal ∧ IsInvariant A G K ∧ K ≠ ⊥ ∧ Nat.card K = n
  have hP : ∃ n, P n := by
    refine ⟨Nat.card G, ?_⟩
    refine ⟨⊤, ?_, ?_, ?_, ?_⟩
    · infer_instance
    · -- `⊤` is invariant under any action.
      refine ⟨?_⟩
      intro a g
      simp
    · simp
    · simp
  -- Choose a witness of minimal cardinality.
  let n0 : ℕ := Nat.find hP
  rcases (Nat.find_spec hP) with ⟨M, hMnorm, hMinv, hMne, hcardM⟩
  refine ⟨M, hMnorm, hMinv, hMne, ?_⟩
  intro K hKnorm hKinv hKne hKle
  by_contra hKneM
  -- If `K ≤ M` but `K ≠ M`, then `|K| < |M|` (finite strict inclusion decreases cardinality).
  have hcard_lt : Nat.card K < Nat.card M := by
    have hle : Nat.card K ≤ Nat.card M := Subgroup.card_le_of_le (H := K) (K := M) hKle
    have hne_card : Nat.card K ≠ Nat.card M := by
      intro hEq
      have hge : Nat.card M ≤ Nat.card K := by simp [hEq]
      have : K = M := Subgroup.eq_of_le_of_card_ge (H := K) (K := M) hKle hge
      exact hKneM this
    exact lt_of_le_of_ne hle hne_card
  -- But then `P (Nat.card K)` contradicts minimality of `n0`.
  have hPK : P (Nat.card K) := ⟨K, hKnorm, hKinv, hKne, rfl⟩
  have : ¬ P (Nat.card K) := by
    -- `Nat.card K < n0` since `Nat.card M = n0`.
    have : Nat.card K < n0 := by simpa [n0, hcardM] using hcard_lt
    exact Nat.find_min hP this
  exact this hPK

end MinimalNormalInvariant

namespace CFSG.LocalAnalysis.EvenBN.U5.Lin43Out
open Subgroup
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_characteristic [Finite G] {S D : Subgroup G} (hDS : D ≤ S)
    (hD : (D.subgroupOf S).Characteristic) {g : G} (hg : g ∈ normalizer (S : Set G)) :
    g ∈ normalizer (D : Set G) := by
  refine mem_normalizer_fintype fun x hx => ?_
  set α : MulAut S := S.normalizerMonoidHom ⟨g, hg⟩ with hα
  have hchar : (D.subgroupOf S).comap α.toMonoidHom = D.subgroupOf S := hD.fixed α
  have hx' : (⟨x, hDS hx⟩ : S) ∈ D.subgroupOf S := hx
  have h1 : (⟨x, hDS hx⟩ : S) ∈ (D.subgroupOf S).comap α.toMonoidHom := by rw [hchar]; exact hx'
  have h2 : α ⟨x, hDS hx⟩ ∈ D.subgroupOf S := h1
  have : ((α ⟨x, hDS hx⟩ : S) : G) = g * x * g⁻¹ := by simp [hα]
  rw [← this]
  exact h2

end CFSG.LocalAnalysis.EvenBN.U5.Lin43Out
