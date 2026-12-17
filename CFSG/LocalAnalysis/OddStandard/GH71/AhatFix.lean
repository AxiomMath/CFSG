module

public import CFSG.LocalAnalysis.OddStandard.GH71.AhatPerm
public import Std.Tactic.BVDecide.Normalize.Prop

public section

namespace CFSG.OddStandard.GH71.AhatB

open Equiv Equiv.Perm Subgroup CFSG.OddStandard.Solomon75.AhatData

@[expose] def fixS (H : Subgroup (Perm (Fin 11))) : Set (Fin 11) := {x | ∀ q ∈ H, q x = x}

theorem mem_fixS {H : Subgroup (Perm (Fin 11))} {x : Fin 11} :
    x ∈ fixS H ↔ ∀ q ∈ H, q x = x := Iff.rfl

theorem fixS_apply {H : Subgroup (Perm (Fin 11))} {p : Perm (Fin 11)}
    (hN : ∀ q ∈ H, p⁻¹ * q * p ∈ H) {x : Fin 11} (hx : x ∈ fixS H) : p x ∈ fixS H := by
  intro q hq
  have h := congrArg p (hx _ (hN q hq))
  simpa using h

theorem card_fixS_modEq {H : Subgroup (Perm (Fin 11))} (hH : IsPGroup 3 H) :
    Nat.card (fixS H) ≡ 2 [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hH.card_modEq_card_fixedPoints (Fin 11)
  have e : MulAction.fixedPoints H (Fin 11) = fixS H := by
    ext x
    rw [MulAction.mem_fixedPoints, mem_fixS]
    exact ⟨fun hx q hq => hx ⟨q, hq⟩, fun hx q => hx q q.2⟩
  rw [e, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.symm.trans (by decide)

theorem shape {F : Set (Fin 11)} (hxo : ∀ k : Fin 8, ∀ x ∈ F, xo k x ∈ F)
    (hg : ∀ x ∈ F, g1 x ∈ F) :
    (∀ x : Fin 11, x.val < 8 → (x ∈ F ↔ (0 : Fin 11) ∈ F)) ∧
      ((9 : Fin 11) ∈ F ↔ (8 : Fin 11) ∈ F) := by
  refine ⟨fun x hx => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hxo ⟨x.val, hx⟩ x h
    have e : xo ⟨x.val, hx⟩ x = 0 := xo_self ⟨x.val, hx⟩
    rwa [e] at this
  · have := hxo ⟨x.val, hx⟩ 0 h
    have e : xo ⟨x.val, hx⟩ 0 = x := xo_zero ⟨x.val, hx⟩
    rwa [e] at this
  · have := hg 9 h
    rwa [show g1 9 = 8 by decide] at this
  · have := hg 8 h
    rwa [show g1 8 = 9 by decide] at this

theorem card_eq_of_iff {F : Set (Fin 11)} (P : Fin 11 → Prop) [DecidablePred P]
    (h : ∀ x, x ∈ F ↔ P x) : Nat.card F = (Finset.univ.filter P).card := by
  have e : F = ↑(Finset.univ.filter P) := by
    ext x
    simp [h]
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

end CFSG.OddStandard.GH71.AhatB
