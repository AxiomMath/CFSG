module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open Subgroup

theorem p_group_normalizer_step {S : Type*} [Group S] [Finite S] {p : ℕ} [hp : Fact p.Prime]
    (hS : IsPGroup p S) {U : Subgroup S} (hU : U < ⊤) :
    ∃ V : Subgroup S, U ≤ V ∧ (U.subgroupOf V).Normal ∧ U.relIndex V = p := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hS
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hS.to_subgroup U)
  have hlt : Nat.card U < Nat.card S := by
    have := card_lt_of_lt hU
    simpa using this
  have hkn : k < n := by
    rw [hk, hn] at hlt
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 hlt
  have hdvd : p ^ (k + 1) ∣ Nat.card S := hn ▸ pow_dvd_pow p hkn
  obtain ⟨V, hV, hUV⟩ := Sylow.exists_subgroup_card_pow_succ hdvd hk
  have hrel : U.relIndex V = p := by
    have h := Subgroup.relIndex_mul_index hUV
    have h2 := (V.card_mul_index : Nat.card V * V.index = Nat.card S)
    have h3 := (U.card_mul_index : Nat.card U * U.index = Nat.card S)
    rw [hk, ← h] at h3
    rw [hV] at h2
    have hVi : 0 < V.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have h4 : p ^ k * (U.relIndex V * V.index) = p ^ k * (p * V.index) := by
      rw [h3, ← h2, pow_succ, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hVi (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) h4)
  refine ⟨V, hUV, ?_, hrel⟩
  apply normal_of_index_eq_minFac_card
  rw [show (U.subgroupOf V).index = p from hrel, hV,
    Nat.Prime.pow_minFac hp.out (Nat.succ_ne_zero k)]

theorem finite_field_prime_power_characteristic {K : Type*} [Field K] {p k : ℕ} (hp : p.Prime)
    (_hk : 1 ≤ k) (hK : Nat.card K = p ^ k) : CharP K p := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hp.pos k).ne')
  have := Fintype.ofFinite K
  obtain ⟨q, hn⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, hn.2] at hK
  have hdvd : ringChar K ∣ p ^ k := hK ▸ dvd_pow_self _ q.ne_zero
  have hq : ringChar K = p := (Nat.prime_dvd_prime_iff_eq hn.1 hp).1 (hn.1.dvd_of_dvd_pow hdvd)
  rw [← hq]
  exact ringChar.charP K

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3

public theorem _root_.CFSG.HardMathSupport.Dickson.DefCharOuter.Export.exc_charP_three_of_card (K : Type) [Field K] [Finite K] {f : ℕ}
    (hK : Nat.card K = (3 ^ f) ^ 3) : CharP K 3 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨s, hs, m, hsp, hm⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card, hK] at hm
  have h1 : s ∣ (3 ^ f) ^ 3 := by
    rw [hm]
    exact dvd_pow_self s m.ne_zero
  have h2 : s = 3 :=
    (Nat.prime_dvd_prime_iff_eq hsp Nat.prime_three).1
      (hsp.dvd_of_dvd_pow (hsp.dvd_of_dvd_pow h1))
  rw [h2] at hs
  exact hs

end CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

public lemma d4_field_charP {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = (p ^ f) ^ 3) : CharP K p := by
  have hq3 : Nat.card K = p ^ (3 * f) := by rw [hK, ← pow_mul, mul_comm]
  exact CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp
    (by omega) hq3

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

namespace CFSG.Quasithin.H13.A7

public theorem _root_.CFSG.LocalAnalysis.UniqueFourCatalog.exc2t_charP_two {F : Type} [Field F] {k : ℕ} (hk : 1 ≤ k) (hF : Nat.card F = 2 ^ k) :
    CharP F 2 :=
  CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two hk hF

end CFSG.Quasithin.H13.A7

namespace CFSG.Quasithin.SmithD37
open scoped Matrix TensorProduct
variable {F : Type} [Field F] [Finite F]

public theorem pow_card_subfield (D : Subfield F) {x : F} (hx : x ∈ D) : x ^ Nat.card D = x := by
  have hfin : Fintype D := Fintype.ofFinite D
  have := FiniteField.pow_card (⟨x, hx⟩ : D)
  rw [← Nat.card_eq_fintype_card] at this
  exact congrArg Subtype.val this

end CFSG.Quasithin.SmithD37

namespace CFSG

public lemma plnf_sign_mul {a b : ZMod 3}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  decide +revert

end CFSG

namespace CFSG

end CFSG

namespace CFSG

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ringChar_subfield' {K : Type} [Field K] (s : Subfield K) : ringChar ↥s = ringChar K := by
  have h : CharP ↥s (ringChar K) :=
    (s.subtype.charP_iff Subtype.val_injective (ringChar K)).2 inferInstance
  exact ringChar.eq ↥s (ringChar K)

end CFSG

namespace CFSG.StandardType.TableB.TwE6
variable {K : Type} [Field K] {σ : K →+* K}

public theorem _root_.CFSG.LieType.Steinberg.CentralExt.TwistedE6Closed.theta_theta_of_card [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) (hσ : ∀ c, σ c = c ^ q)
    (c : K) : σ (σ c) = c := by
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  rw [hσ, hσ, ← pow_mul, ← sq, ← hK]
  exact FiniteField.pow_card c

end CFSG.StandardType.TableB.TwE6

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.K147L2Fac
open scoped MatrixGroups
variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

public theorem natCard_eq_two_pow : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  rwa [Nat.card_zmod] at this

end CFSG.LocalAnalysis.UniquenessCase.UC22.K147L2Fac

namespace CFSG.ComponentClassification.CatLeafProof

public theorem ringChar_eq_of_card {K : Type} [Field K] {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = p ^ f) : ringChar K = p := by
  have : CharP K p :=
    LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp hf hK
  exact ringChar.eq K p

end CFSG.ComponentClassification.CatLeafProof
