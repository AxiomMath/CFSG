module

public import CFSG.Holt.Basic

public section

namespace CFSG.Holt

open MulAction CFSG.Open

variable {X : Type*} [Group X]

section Sylow

variable [Finite X] {p : ℕ} [Fact p.Prime]

theorem card_eq_of_fusionIsSylowIn {P K : Subgroup X} (hP : fusionIsSylowIn p P K) :
    Nat.card P = p ^ (Nat.card K).factorization p := by
  obtain ⟨T, hT⟩ := exists_sylow_map_eq_of_fusionIsSylowIn hP
  rw [← hT, Subgroup.card_map_of_injective K.subtype_injective]
  exact T.card_eq_multiplicity

theorem fusionIsSylowIn_of_card_eq {P K : Subgroup X} (hPK : P ≤ K) (hP : IsPGroup p P)
    (hcard : Nat.card P = p ^ (Nat.card K).factorization p) : fusionIsSylowIn p P K := by
  refine ⟨hPK, hP, fun Q hQK hQ hPQ => ?_⟩
  obtain ⟨R, hQR, hR⟩ := exists_fusionIsSylowIn_ge hQ hQK
  have hPR : P = R := Subgroup.eq_of_le_of_card_ge (hPQ.trans hQR)
    (by rw [card_eq_of_fusionIsSylowIn hR, hcard])
  exact le_antisymm (hQR.trans hPR.ge) hPQ

theorem exists_mem_conj_of_fusionIsSylowIn {P Q K : Subgroup X} (hP : fusionIsSylowIn p P K)
    (hQ : fusionIsSylowIn p Q K) : ∃ k ∈ K, ∀ x : X, x ∈ Q ↔ k⁻¹ * x * k ∈ P := by
  obtain ⟨SP, hSP⟩ := exists_sylow_map_eq_of_fusionIsSylowIn hP
  obtain ⟨SQ, hSQ⟩ := exists_sylow_map_eq_of_fusionIsSylowIn hQ
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K SP SQ
  refine ⟨k, k.2, fun x => ?_⟩
  rw [← hSP, ← hSQ, ← hk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨k⁻¹ * y * k, Timmesfeld.Bridge.OddTransp.mem_conj_sylow_iff.mp hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨k * y * k⁻¹, Timmesfeld.Bridge.OddTransp.mem_conj_sylow_iff.mpr ?_, ?_⟩
    · rw [show k⁻¹ * (k * y * k⁻¹) * k = y by group]
      exact hy
    · rw [map_mul, map_mul, hyx, map_inv, Subgroup.coe_subtype]
      group

end Sylow

end CFSG.Holt

end

namespace CFSG.Holt.H78
open CFSG.Holt
open CFSG.Open
open scoped Pointwise

public theorem fusionIsSylowIn_inf_of_conj_mem'' {X : Type*} [Group X] [Finite X] {p : ℕ}
    [Fact p.Prime] {S H N : Subgroup X} (hS : fusionIsSylowIn p S H) (hNH : N ≤ H)
    (hN : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) : fusionIsSylowIn p (S ⊓ N) N := by
  refine ⟨inf_le_right, hS.2.1.to_le inf_le_left, fun P hPN hP hle => ?_⟩
  obtain ⟨R, hPR, hR⟩ := exists_fusionIsSylowIn_ge hP (hPN.trans hNH)
  obtain ⟨k, hk, hkR⟩ := exists_mem_conj_of_fusionIsSylowIn hS hR
  have hconj : ∀ x ∈ P, k⁻¹ * x * k ∈ S ⊓ N := fun x hx => ⟨(hkR x).mp (hPR hx), by
    simpa using hN k⁻¹ (inv_mem hk) x (hPN hx)⟩
  have hcard : Nat.card P ≤ Nat.card ↥(S ⊓ N) := Nat.card_le_card_of_injective
    (fun x : P => (⟨k⁻¹ * x * k, hconj x x.2⟩ : ↥(S ⊓ N))) (fun x y h => by
      have h' := congrArg Subtype.val h
      simp only [mul_left_inj, mul_right_inj] at h'
      exact Subtype.ext h')
  exact (Subgroup.eq_of_le_of_card_ge hle hcard).symm

end CFSG.Holt.H78
