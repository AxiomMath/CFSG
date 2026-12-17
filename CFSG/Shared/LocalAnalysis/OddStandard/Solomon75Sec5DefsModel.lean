module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec5Defs
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Lemma51Tools
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec4Conj
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec5DefsModel

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem cn_sqrt_center {n : ℕ} (hn : 8 ≤ n) {F : Subgroup X} {t : X} (ht2 : t ^ 2 = 1)
    (htN : t ∈ normalizer (F : Set X)) (hFn : IsDoubleCoverOfAlt (↥F ⧸ pPrimeCore 2 ↥F) n)
    (hcent : ¬ CentModOdd F t) :
    ∃ f ∈ F ⊓ cen t, f ^ (2 ^ 2) = 1 ∧ f ^ 2 ∉ pPrimeCoreOf 2 F ∧
      ∀ a ∈ F, ⁅a, f ^ 2⁆ ∈ pPrimeCoreOf 2 F := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C : AhatData.CoverSetup n (↥F ⧸ pPrimeCore 2 ↥F) := AhatData.CoverSetup.ofCover hFn with hC
  set α : MulAut (↥F ⧸ pPrimeCore 2 ↥F) := quotConj htN with hα
  obtain ⟨σ, hσ⟩ := exists_induces_perm (by omega) (by omega) C α
  have hα2 : α * α = 1 := MulEquiv.ext fun y => cn_quotConj_sq ht2 htN y
  have hσ2 : σ * σ = 1 := by
    have h1 := hσ.mul' hσ
    rw [hα2] at h1
    exact induces_unique (by omega) h1 C.induces_one'
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    apply hcent
    have h1 := cn_induces_one_eq hσ
    intro a ha
    have h2 : α (QuotientGroup.mk ⟨a⁻¹, F.inv_mem ha⟩) = QuotientGroup.mk ⟨a⁻¹, F.inv_mem ha⟩ := by
      rw [h1]
      rfl
    rw [hα, cn_quotConj_mk] at h2
    have h3 := QuotientGroup.eq.1 h2.symm
    refine ⟨_, h3, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, coe_conjAut,
      commutatorElement_def, inv_inv]
    group
  obtain ⟨k, hk⟩ := Equiv.Perm.two_dvd_card_supportFinset (by rw [pow_two]; exact hσ2)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      apply hσ1
      rw [h0, mul_zero, Finset.card_eq_zero, Equiv.Perm.supportFinset_eq_empty_iff] at hk
      exact hk
    · exact h0
  obtain ⟨x, hxfix, hx1, hxz⟩ := hσ.exists_mem_fixSub_sq_ne_one hn hσ2 hk hk1
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have hx4 : (QuotientGroup.mk a : ↥F ⧸ pPrimeCore 2 ↥F) ^ (2 ^ 2) = 1 := by
    have h1 := orderOf_dvd_natCard (⟨_, hxz⟩ : ↥(center (↥F ⧸ pPrimeCore 2 ↥F)))
    rw [hFn.2.1] at h1
    have h2 := orderOf_dvd_iff_pow_eq_one.1 h1
    have h3 := congrArg Subtype.val h2
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at h3
    calc (QuotientGroup.mk a : ↥F ⧸ pPrimeCore 2 ↥F) ^ (2 ^ 2)
        = (QuotientGroup.mk a * QuotientGroup.mk a) ^ 2 := by
          rw [← pow_two, ← pow_mul]
          norm_num
      _ = 1 := h3
  have ha4 : (a : X) ^ (2 ^ 2) ∈ pPrimeCoreOf 2 F := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx4
    exact ⟨_, hx4, by simp⟩
  have hOcop : Nat.Coprime 2 (Nat.card (pPrimeCoreOf 2 F)) :=
    Nat.coprime_two_left.2 (odd_card_oddCoreOf F)
  obtain ⟨m, hm4, ham⟩ := exists_zpow_twoElt_of_pow_mem hOcop ha4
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
    have h1 : α (QuotientGroup.mk ((⟨y, hyF⟩ : ↥F)⁻¹)) =
        QuotientGroup.mk ((⟨y, hyF⟩ : ↥F)⁻¹) := by
      rw [QuotientGroup.mk_inv, map_inv, hya]
      exact congrArg (·⁻¹) (hxfix : α (QuotientGroup.mk a) = QuotientGroup.mk a)
    rw [hα, cn_quotConj_mk] at h1
    have h3 := QuotientGroup.eq.1 h1.symm
    refine ⟨_, h3, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, coe_conjAut,
      commutatorElement_def, inv_inv]
    group
  obtain ⟨c, hc, hc4, hcy⟩ := exists_twoElt_centralizer_of_comm_mem ht2 htO hyF hyt hm4
  have hcF : c ∈ F := hc.1
  have hcx : (QuotientGroup.mk (⟨c, hcF⟩ : ↥F) : ↥F ⧸ pPrimeCore 2 ↥F) = QuotientGroup.mk a := by
    rw [← hya, QuotientGroup.eq]
    obtain ⟨w, hw, hwe⟩ := hcy
    have : (⟨c, hcF⟩ : ↥F)⁻¹ * ⟨y, hyF⟩ = w := Subtype.ext (by simpa using hwe.symm)
    rw [this]
    exact hw
  refine ⟨c, hc, hc4, ?_, fun a' ha' => ?_⟩
  · rintro ⟨w, hw, hwe⟩
    apply hx1
    rw [← hcx, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    have : (⟨c, hcF⟩ : ↥F) * ⟨c, hcF⟩ = w :=
      Subtype.ext (by rw [show (w : X) = c ^ 2 from hwe, pow_two]; rfl)
    rw [this]
    exact hw
  · have hz := Subgroup.mem_center_iff.1 hxz (QuotientGroup.mk ⟨a', ha'⟩)
    rw [← hcx] at hz
    have h1 : QuotientGroup.mk' (pPrimeCore 2 ↥F) ⁅(⟨a', ha'⟩ : ↥F), ⟨c, hcF⟩ ^ 2⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, map_pow,
        QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, pow_two]
      exact hz
    refine ⟨_, (QuotientGroup.eq_one_iff _).1 h1, ?_⟩
    show ((⁅(⟨a', ha'⟩ : ↥F), ⟨c, hcF⟩ ^ 2⁆ : ↥F) : X) = _
    simp [commutatorElement_def]

end CFSG.OddStandard.Solomon75
