module

public import CFSG.Sporadic.Schreier.Co3CertBase
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.RankThree.Native.Co3FiveCentralizers
import Certificates.Certificate36903

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.RankThree.Native
open CFSG.Sporadic.Schreier.Co3
open CFSG.Monster.B.Fischer
open CFSG.Monster.B.Mathieu
open CFSG.HardMathSupport.Solomon.Coordinator.Co3Pump
open scoped Pointwise

public theorem no_order25_centralized {s : Equiv.Perm (Fin 276)} (hs : s ∈ co3P)
    (hs3 : orderOf s = 3) {E : Subgroup (Equiv.Perm (Fin 276))} (hEP : E ≤ co3P)
    (hE : Nat.card E = 25) (hcomm : ∀ e ∈ E, e * s = s * e) : False := by
  classical
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hQcard : Nat.card (co3FiveQ.subgroupOf co3P) =
      5 ^ (Nat.card co3P).factorization 5 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe co3FiveQ_le_P).toEquiv, card_co3FiveQ,
      factorization_card_co3P_five]
    norm_num
  have hEG : IsPGroup 5 (E.subgroupOf co3P) := by
    refine IsPGroup.of_card (n := 2) ?_
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEP).toEquiv, hE]
    norm_num
  obtain ⟨g, hg⟩ := exists_conj_le_sylow_of_card (co3FiveQ.subgroupOf co3P) (E.subgroupOf co3P)
    hQcard hEG
  set gP : Equiv.Perm (Fin 276) := (g : Equiv.Perm (Fin 276)) with hgP
  have hgmem : gP ∈ co3P := g.2
  set E' : Subgroup (Equiv.Perm (Fin 276)) := E.map (MulAut.conj gP).toMonoidHom with hE'
  have hE'Q : E' ≤ co3FiveQ := by
    rintro _ ⟨e, he, rfl⟩
    have := hg ⟨e, hEP he⟩ (Subgroup.mem_subgroupOf.2 he)
    exact Subgroup.mem_subgroupOf.1 this
  have hE'card : Nat.card E' = 25 := by
    rw [hE', Subgroup.card_map_of_injective (MulAut.conj gP).injective, hE]
  set s' : Equiv.Perm (Fin 276) := gP * s * gP⁻¹ with hs'
  have hs'P : s' ∈ co3P := co3P.mul_mem (co3P.mul_mem hgmem hs) (co3P.inv_mem hgmem)
  have hs'3 : orderOf s' = 3 := by
    have := (MulAut.conj gP : Equiv.Perm (Fin 276) ≃* Equiv.Perm (Fin 276)).orderOf_eq s
    simpa [MulAut.conj_apply, hs3] using this
  have hcomm' : ∀ e ∈ E', e * s' = s' * e := by
    rintro _ ⟨e, he, rfl⟩
    have := hcomm e he
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hs']
    calc gP * e * gP⁻¹ * (gP * s * gP⁻¹) = gP * (e * s) * gP⁻¹ := by group
      _ = gP * (s * e) * gP⁻¹ := by rw [this]
      _ = gP * s * gP⁻¹ * (gP * e * gP⁻¹) := by group
  have hx25 : co3FiveLine 25 ∈ E' := by
    have hAcard : Nat.card co3FiveQ = 125 := card_co3FiveQ
    have hApg : IsPGroup 5 co3FiveQ := IsPGroup.of_card (n := 3) (by rw [hAcard]; norm_num)
    have : Group.IsNilpotent co3FiveQ := hApg.isNilpotent
    set B : Subgroup co3FiveQ := E'.subgroupOf co3FiveQ with hB
    have hBcard : Nat.card B = 25 := by
      rw [hB, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE'Q).toEquiv, hE'card]
    have hBindex : B.index = 5 := by
      have := B.card_mul_index
      rw [hBcard, hAcard] at this
      omega
    have hBnormal : B.Normal := by
      apply Subgroup.normal_of_index_eq_minFac_card
      rw [hBindex, hAcard]
      norm_num
    have hBne : B ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hBcard
      omega
    obtain ⟨⟨z, hzmem⟩, hz1⟩ :=
      (Subgroup.ne_bot_iff_exists_ne_one).1 (Group.IsNilpotent.inf_center_ne_bot_of_normal hBne)
    obtain ⟨hzB, hzc⟩ := Subgroup.mem_inf.1 hzmem
    have hzE : (z : Equiv.Perm (Fin 276)) ∈ E' := Subgroup.mem_subgroupOf.1 hzB
    have hz1' : (z : Equiv.Perm (Fin 276)) ≠ 1 := fun h => hz1 (Subtype.ext (Subtype.ext h))
    have hzx : (z : Equiv.Perm (Fin 276)) ∈ Subgroup.zpowers (co3FiveLine 25) := by
      rw [← co3FiveCentA_eq]
      refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_iff.2 fun a ha => ?_, ?_⟩
      · have ha' : a ∈ co3FiveQ := co3FiveA_eq_Q ▸ ha
        exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hzc ⟨a, ha'⟩)
      · exact co3FiveA_le_C25 (by rw [co3FiveA_eq_Q]; exact z.2)
    have hcx : Nat.card (Subgroup.zpowers (co3FiveLine 25)) = 5 := by
      rw [Nat.card_zpowers, orderOf_co3FiveLine]
    have hz5 : orderOf (z : Equiv.Perm (Fin 276)) = 5 := by
      have hd : orderOf (z : Equiv.Perm (Fin 276)) ∣ 5 := by
        have := Subgroup.orderOf_dvd_natCard _ hzx
        rwa [hcx] at this
      rcases (Nat.dvd_prime (by norm_num)).1 hd with h | h
      · exact absurd (orderOf_eq_one_iff.1 h) hz1'
      · exact h
    have heq : Subgroup.zpowers (z : Equiv.Perm (Fin 276)) =
        Subgroup.zpowers (co3FiveLine 25) :=
      Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hzx) (by
        rw [hcx, Nat.card_zpowers, hz5])
    have hx25z : co3FiveLine 25 ∈ Subgroup.zpowers (z : Equiv.Perm (Fin 276)) := by
      rw [heq]
      exact Subgroup.mem_zpowers _
    exact (Subgroup.zpowers_le).2 hzE hx25z
  have hs'C : s' ∈ co3FiveC25 := by
    rw [co3FiveC25_eq]
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, hs'P⟩
    exact (hcomm' _ hx25).symm
  obtain ⟨i, hi, hrep⟩ := enumOK_exists_rep CertificateChecks.KernelCo3Five.keysOK co3Five_C25_facts.enum hs'C
  set t : Array ℕ := co3FiveC25Cert.pts[i]! with ht
  have hs'3' : s' ^ 3 = 1 := hs'3 ▸ pow_orderOf_eq_one s'
  have hs'1 : s' ≠ 1 := fun h => by rw [h, orderOf_one] at hs'3; omega
  have hcount : ((List.range co3FiveQCert.pts.size).filter
      fun j => commA 276 co3FiveQCert.pts[j]! t).length < 25 := by
    have hfive : fiveCheck () = true := Certificates.certificate36903.2.2.2
    simp only [fiveCheck] at hfive
    have := allLt_spec hfive hi
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    rcases this with (h1 | h2) | h3
    · rw [(eqA_iff (rep_powArr hrep 3) rep_idA).2 hs'3'] at h1
      exact absurd h1 (by decide)
    · exact absurd ((eqA_iff hrep rep_idA).1 h2) hs'1
    · exact h3
  let J : Finset ℕ := ((List.range co3FiveQCert.pts.size).filter
    fun j => commA 276 co3FiveQCert.pts[j]! t).toFinset
  have hJ : J.card < 25 := lt_of_le_of_lt (List.toFinset_card_le _) hcount
  have hmem : ∀ e ∈ E', ∃ j, j ∈ J ∧ Rep 276 co3FiveQCert.pts[j]! e := by
    intro e he
    obtain ⟨j, hj, hjrep⟩ := enumOK_exists_rep CertificateChecks.KernelCo3Five.keysOK co3Five_Q_facts.enum (hE'Q he)
    refine ⟨j, ?_, hjrep⟩
    simp only [J, List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨hj, (commA_iff hjrep hrep).2 (hcomm' e he)⟩
  choose! f hfJ hfrep using hmem
  let F : E' → J := fun e => ⟨f e, hfJ e e.2⟩
  have hF : Function.Injective F := by
    intro e₁ e₂ h
    have h' : f e₁ = f e₂ := congrArg Subtype.val h
    exact Subtype.ext ((hfrep e₁ e₁.2).unique (h' ▸ hfrep e₂ e₂.2))
  have hle := Nat.card_le_card_of_injective F hF
  rw [hE'card, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  omega

end CFSG.HardMathSupport.Solomon.Coordinator
