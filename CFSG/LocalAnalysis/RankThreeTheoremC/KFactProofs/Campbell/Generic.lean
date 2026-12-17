module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.Basic
public import CFSG.Quasithin.Background.A1bBasic
public import CFSG.Quasithin.Background.C4Defs
public import CFSG.Quasithin.Background.F1Models
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs_2
import CFSG.Shared.Open.LocalVocabulary_7

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell

section
open CFSG.Open Subgroup CFSG.QuasithinUnique.Setup.Family
open scoped Pointwise

variable {A : Type} [Group A] [Finite A] {X K R P : Subgroup A}

end

section
open CFSG.Open Subgroup CFSG.QuasithinUnique.Setup.Family
open scoped Pointwise commutatorElement

variable {A : Type} [Group A] [Finite A] {X K R P : Subgroup A}

omit [Finite A] in
theorem normalizer_omegaCenter {N Y : Subgroup A} (hY : Y ≤ normalizer (N : Set A)) :
    Y ≤ normalizer (omegaCenter N : Set A) :=
  hY.trans (normalizer_le_normalizer_omegaCenter N)

omit [Finite A] in
theorem omegaOneCenterOf_eq_omegaCenter (S : Subgroup A) :
    CFSG.Quasithin.omegaOneCenterOf S = omegaCenter S := by
  have hset : {x | x ∈ CFSG.Quasithin.centerOf S ∧ x ^ 2 = 1} = (omegaCenter S : Set A) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_omegaCenter, CFSG.Quasithin.centerOf,
      Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨⟨hxS, hxc⟩, hx2⟩
      exact ⟨hxS, fun s hs => (hxc s hs).symm, hx2⟩
    · rintro ⟨hxS, hxc, hx2⟩
      exact ⟨⟨hxS, fun s hs => (hxc s hs).symm⟩, hx2⟩
  show Subgroup.closure {x | x ∈ CFSG.Quasithin.centerOf S ∧ x ^ 2 = 1} = omegaCenter S
  rw [hset, Subgroup.closure_eq]

end

section
open CFSG.Open Subgroup CFSG.QuasithinUnique.Setup.Family
open scoped Pointwise

variable {A : Type} [Group A] [Finite A] {X K R P : Subgroup A}

omit [Finite A] in
theorem bot_conditions (X K : Subgroup A) :
    K ≤ centralizer ((⊥ : Subgroup A) : Set A) ∧ X ≤ normalizer ((⊥ : Subgroup A) : Set A) := by
  refine ⟨fun k _ => ?_, fun g _ => ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hh
    rw [hh, one_mul, mul_one]
  · rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      rw [Subgroup.mem_bot] at hh ⊢
      rw [hh]
      group
    · intro hh
      rw [Subgroup.mem_bot] at hh ⊢
      have : g * h * g⁻¹ = 1 := hh
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = 1 := by rw [this]; group

omit [Finite A] in
theorem CampbellHyp.c134CQ_conditions (h : CampbellHyp X K R P) :
    K ≤ centralizer ((CFSG.Quasithin.c134CQ X K : Subgroup A) : Set A) ∧
      X ≤ normalizer ((CFSG.Quasithin.c134CQ X K : Subgroup A) : Set A) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro c hc
    exact ((Subgroup.mem_centralizer_iff.1 hc.2) k hk).symm
  · have hQ : X ≤ normalizer ((CFSG.Quasithin.c134Q X K : Subgroup A) : Set A) :=
      Quasithin.H13.A5.le_normalizer_commutator (AGLEmbeddingD2.le_normalizer_twoCore X) h.K_normal
    have hC : X ≤ normalizer ((centralizer (K : Set A) : Subgroup A) : Set A) :=
      fun g hg => mem_normalizer_centralizer_of_mem_normalizer (h.K_normal hg)
    exact le_normalizer_inf_of hQ hC
end

section
open CFSG.Open Subgroup CFSG.QuasithinUnique.Setup.Family
open scoped Pointwise

variable {A : Type} [Group A] [Finite A] {X K R P : Subgroup A}

theorem closure_odd_of_perfect {K : Subgroup A} (hK : ⁅K, K⁆ = K) :
    K ≤ Subgroup.closure {k | k ∈ K ∧ Odd (orderOf k)} := by
  have hperf : Group.IsPerfect K := Subgroup.isPerfect_iff.2 hK
  have hN : ((CFSG.Quasithin.opResidual 2 K).subgroupOf K).Normal :=
    CFSG.Quasithin.opResidual_normal 2 K
  have hpg : IsPGroup 2 (K ⧸ (CFSG.Quasithin.opResidual 2 K).subgroupOf K) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨k, hk⟩ := CFSG.Quasithin.exists_pow_mem_opResidual (p := 2) (A := K) x.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact hk
  have : Subsingleton (K ⧸ (CFSG.Quasithin.opResidual 2 K).subgroupOf K) := by
    by_contra hns
    have : Nontrivial (K ⧸ (CFSG.Quasithin.opResidual 2 K).subgroupOf K) :=
      not_subsingleton_iff_nontrivial.1 hns
    exact Group.IsPerfect.not_isNilpotent _ hpg.isNilpotent
  have hres : CFSG.Quasithin.opResidual 2 K =
      Subgroup.closure {k | k ∈ K ∧ Odd (orderOf k)} := by
    simp only [CFSG.Quasithin.opResidual, Nat.coprime_two_right]
  intro x hx
  rw [← hres]
  have hx1 : (QuotientGroup.mk ⟨x, hx⟩ :
      K ⧸ (CFSG.Quasithin.opResidual 2 K).subgroupOf K) = 1 := Subsingleton.elim _ _
  exact (Subgroup.mem_subgroupOf).1 ((QuotientGroup.eq_one_iff _).1 hx1)

omit [Finite A] in
theorem centralizes_of_odd_generation {K : Subgroup A}
    (hKgen : K ≤ Subgroup.closure {k | k ∈ K ∧ Odd (orderOf k)}) {e : A}
    (h : ∀ k ∈ K, Odd (orderOf k) →
      (e⁻¹ * (k * e * k⁻¹)) ^ 2 = 1 ∧ k * (e⁻¹ * (k * e * k⁻¹)) * k⁻¹ = e⁻¹ * (k * e * k⁻¹) ∧
        e * (e⁻¹ * (k * e * k⁻¹)) = (e⁻¹ * (k * e * k⁻¹)) * e) :
    ∀ k ∈ K, k * e * k⁻¹ = e := by
  have hodd : ∀ k ∈ K, Odd (orderOf k) → k * e = e * k := by
    intro k hk hko
    obtain ⟨hc2, hkc, -⟩ := h k hk hko
    set c : A := e⁻¹ * (k * e * k⁻¹) with hc
    have hke : k * e * k⁻¹ = e * c := by rw [hc, mul_inv_cancel_left]
    have hpow : ∀ j : ℕ, k ^ j * e * (k ^ j)⁻¹ = e * c ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : k ^ (j + 1) * e * (k ^ (j + 1))⁻¹ = k * (k ^ j * e * (k ^ j)⁻¹) * k⁻¹ := by
          rw [pow_succ', mul_inv_rev]
          simp only [mul_assoc]
        have h2 : k * c ^ j * k⁻¹ = c ^ j := by
          have := map_pow (MulAut.conj k) c j
          simp only [MulAut.conj_apply] at this
          rw [this, hkc]
        have h3 : k * (e * c ^ j) * k⁻¹ = (k * e * k⁻¹) * (k * c ^ j * k⁻¹) := by
          have := map_mul (MulAut.conj k) e (c ^ j)
          simpa only [MulAut.conj_apply] using this
        rw [h1, ih, h3, h2, hke, pow_succ', mul_assoc]
    have h4 := hpow (orderOf k)
    rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h4
    obtain ⟨m, hm⟩ := hko
    have h5 : c ^ orderOf k = c := by
      rw [hm, pow_succ, pow_mul, hc2, one_pow, one_mul]
    rw [h5] at h4
    have hc1 : c = 1 := by
      have : e * c = e * 1 := by rw [mul_one]; exact h4.symm
      exact mul_left_cancel this
    rw [hc1, mul_one] at hke
    calc k * e = (k * e * k⁻¹) * k := by rw [inv_mul_cancel_right]
      _ = e * k := by rw [hke]
  have hsub : Subgroup.closure {k | k ∈ K ∧ Odd (orderOf k)} ≤ Subgroup.centralizer {e} := by
    rw [Subgroup.closure_le]
    rintro k ⟨hk, hko⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact hodd k hk hko
  intro k hk
  have hk' := Subgroup.mem_centralizer_singleton_iff.1 (hsub (hKgen hk))
  rw [hk', mul_inv_cancel_right]
end

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell
