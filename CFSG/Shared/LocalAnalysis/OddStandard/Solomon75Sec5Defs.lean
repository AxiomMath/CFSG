module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec5Defs
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Lemma51Tools

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem cn_lift_fixed {F : Subgroup X} {t : X} (ht2 : t ^ 2 = 1)
    (htN : t ∈ normalizer (F : Set X)) (a : ↥F) {j : ℕ}
    (hfix : quotConj htN (QuotientGroup.mk a) = QuotientGroup.mk a)
    (hj : (QuotientGroup.mk a : ↥F ⧸ pPrimeCore 2 ↥F) ^ (2 ^ j) = 1) :
    ∃ c ∈ F ⊓ cen t, c ^ (2 ^ j) = 1 ∧ ∃ hcF : c ∈ F,
      (QuotientGroup.mk (⟨c, hcF⟩ : ↥F) : ↥F ⧸ pPrimeCore 2 ↥F) = QuotientGroup.mk a := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have haj : (a : X) ^ (2 ^ j) ∈ pPrimeCoreOf 2 F := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hj
    exact ⟨_, hj, by simp⟩
  have hOcop : Nat.Coprime 2 (Nat.card (pPrimeCoreOf 2 F)) :=
    Nat.coprime_two_left.2 (odd_card_oddCoreOf F)
  obtain ⟨m, hmj, ham⟩ := exists_zpow_twoElt_of_pow_mem hOcop haj
  set y : X := (a : X) ^ m with hy
  have hyF : y ∈ F := F.zpow_mem a.2 m
  have hya : (QuotientGroup.mk (⟨y, hyF⟩ : ↥F) : ↥F ⧸ pPrimeCore 2 ↥F) = QuotientGroup.mk a := by
    rw [QuotientGroup.eq]
    obtain ⟨w, hw, hwe⟩ := ham
    have : (⟨y, hyF⟩ : ↥F)⁻¹ * a = w⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [show (w : X) = (a : X)⁻¹ * y from hwe]
      group
    rw [this]
    exact (pPrimeCore 2 ↥F).inv_mem hw
  have htO : t ∈ normalizer (pPrimeCoreOf 2 F : Set X) :=
    mem_normalizer_oddCoreOf_of_mem_normalizer htN
  have hyt : ⁅y, t⁆ ∈ pPrimeCoreOf 2 F := by
    have h1 : quotConj htN (QuotientGroup.mk ((⟨y, hyF⟩ : ↥F)⁻¹)) =
        QuotientGroup.mk ((⟨y, hyF⟩ : ↥F)⁻¹) := by
      rw [QuotientGroup.mk_inv, map_inv, hya, hfix]
    rw [cn_quotConj_mk] at h1
    have h3 := QuotientGroup.eq.1 h1.symm
    refine ⟨_, h3, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, coe_conjAut,
      commutatorElement_def, inv_inv]
    group
  obtain ⟨c, hc, hcj, hcy⟩ := exists_twoElt_centralizer_of_comm_mem ht2 htO hyF hyt hmj
  refine ⟨c, hc, hcj, hc.1, ?_⟩
  rw [← hya, QuotientGroup.eq]
  obtain ⟨w, hw, hwe⟩ := hcy
  have : (⟨c, hc.1⟩ : ↥F)⁻¹ * ⟨y, hyF⟩ = w := Subtype.ext (by simpa using hwe.symm)
  rw [this]
  exact hw

end CFSG.OddStandard.Solomon75
