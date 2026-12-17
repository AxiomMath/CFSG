module

public import CFSG.HardMathSupport.Solomon.Coordinator.YS08.Spor.Numerics
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.SuzThree
public import CFSG.RankThree.Native.SuzFiveCentralizers
public import Certificates.Certificate36907
public import CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.Arith
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.PGroup
import Certificates.Kernel.SuzPump.PairFacts
import CFSG.Shared.HardMathSupport.Timmesfeld.SporadicBalance.SuzThree
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.YS08

open CFSG.Open CFSG.Blueprint CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.Certificates.Native CFSG.RankThree.Native CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.SuzT CFSG.HardMathSupport.Timmesfeld.Coordinator
  CFSG.HardMathSupport.Timmesfeld.Tables.Census CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier
  CFSG.HardMathSupport.Solomon.Coordinator.SuzPump CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Sporadic.SuzOddCore (suzM suzT suzEquivM suzM_le_suzT)

namespace SuzCopy

section Generic

open scoped Pointwise


end Generic

section Checks



end Checks

section Facts


noncomputable def xA : Equiv.Perm (Fin 1782) := permOfArr 1782 (rebuild (levels ()) xAβ)

theorem fuse_facts :
    Rep 1782 (rebuild (levels ()) xAβ) xA ∧ xA ∈ suzM ∧ xA ^ 3 = 1 ∧ xA ≠ 1 ∧
    (∀ i < 6, ∀ k < (suzFiveCCert i).pts.size, ∀ p : Equiv.Perm (Fin 1782),
      Rep 1782 (suzFiveCCert i).pts[k]! p → p ^ 3 = 1 → p ≠ 1 →
        ∃ n ∈ suzM, n * p * n⁻¹ = xA ∨ n * p * n⁻¹ = yPerm) ∧
    (∀ k < (suzFiveCCert 0).pts.size, ∀ p : Equiv.Perm (Fin 1782),
      Rep 1782 (suzFiveCCert 0).pts[k]! p → p ^ 3 = 1 → p ≠ 1 →
        p * suzFiveLine 1 ≠ suzFiveLine 1 * p) := by
  have h := Certificates.certificate36907.1
  unfold fuseCheck at h
  have hrep : Rep 1782 (suzFiveLineArr 1) (suzFiveLine 1) := rep_suzFiveLine 1
  exact fuseCheckG_sound rep_y hrep h


end Facts

section Classes


theorem exists_conj_into_C {s g : Equiv.Perm (Fin 1782)} (hs : s ∈ suzM) (hg : g ∈ suzM)
    (hg5 : orderOf g = 5) (hcomm : g * s = s * g) :
    ∃ h ∈ suzM, ∃ i : Fin 6, h * s * h⁻¹ ∈ suzFiveC i := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set E : Subgroup (Equiv.Perm (Fin 1782)) := Subgroup.zpowers g with hE
  have hEP : E ≤ suzM := (Subgroup.zpowers_le).2 hg
  have hEcard : Nat.card E = 5 := by rw [hE, Nat.card_zpowers, hg5]
  have hEG : IsPGroup 5 (E.subgroupOf suzM) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEP).toEquiv, hEcard]
    norm_num
  obtain ⟨k, hk⟩ := CFSG.exists_conj_le_sylow_of_card (suzFiveQ.subgroupOf suzM) (E.subgroupOf suzM)
    card_suzFiveQ_sylow hEG
  set kP : Equiv.Perm (Fin 1782) := (k : Equiv.Perm (Fin 1782)) with hkP
  have hgq : kP * g * kP⁻¹ ∈ suzFiveQ :=
    Subgroup.mem_subgroupOf.1 (hk ⟨g, hg⟩ (Subgroup.mem_subgroupOf.2 (Subgroup.mem_zpowers g)))
  set g' := kP * g * kP⁻¹ with hg'
  have hg'5 : orderOf g' = 5 := by rw [hg', Monster.GMS.orderOf_conj_aux, hg5]
  have hH : Subgroup.zpowers g' ∈
      {H : Subgroup (Equiv.Perm (Fin 1782)) | H ≤ suzFiveQ ∧ Nat.card H = 5} :=
    ⟨(Subgroup.zpowers_le).2 hgq, by rw [Nat.card_zpowers, hg'5]⟩
  rw [suzFiveQ_lines.1] at hH
  obtain ⟨i, hi⟩ := hH
  have hxg : suzFiveLine i ∈ Subgroup.zpowers g' := by
    rw [← hi]
    exact Subgroup.mem_zpowers _
  set s' := kP * s * kP⁻¹ with hs'
  have hcomm' : g' * s' = s' * g' := by
    rw [hg', hs']
    calc kP * g * kP⁻¹ * (kP * s * kP⁻¹) = kP * (g * s) * kP⁻¹ := by group
      _ = kP * (s * g) * kP⁻¹ := by rw [hcomm]
      _ = kP * s * kP⁻¹ * (kP * g * kP⁻¹) := by group
  have hxs : suzFiveLine i * s' = s' * suzFiveLine i := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hxg
    rw [← hm]
    exact (Commute.zpow_left (show Commute g' s' from hcomm') m).eq
  have hs'M : s' ∈ suzM := suzM.mul_mem (suzM.mul_mem k.2 hs) (suzM.inv_mem k.2)
  have hC : suzFiveC i = Subgroup.centralizer {suzFiveLine i} ⊓ suzT := suzFiveC_eq i.2
  refine ⟨kP, k.2, i, ?_⟩
  rw [hC]
  exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 hxs.symm, suzM_le_suzT hs'M⟩

theorem no_order25_centralized {s : Equiv.Perm (Fin 1782)} (hs : s ∈ suzM)
    (hs3 : orderOf s = 3) {E : Subgroup (Equiv.Perm (Fin 1782))} (hEP : E ≤ suzM)
    (hE : Nat.card E = 25) (hcomm : ∀ e ∈ E, e * s = s * e) : False := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hEG : IsPGroup 5 (E.subgroupOf suzM) := by
    refine IsPGroup.of_card (n := 2) ?_
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEP).toEquiv, hE]
    norm_num
  obtain ⟨k, hk⟩ := CFSG.exists_conj_le_sylow_of_card (suzFiveQ.subgroupOf suzM) (E.subgroupOf suzM)
    card_suzFiveQ_sylow hEG
  set kP : Equiv.Perm (Fin 1782) := (k : Equiv.Perm (Fin 1782)) with hkP
  set E' : Subgroup (Equiv.Perm (Fin 1782)) := E.map (MulAut.conj kP).toMonoidHom with hE'
  have hE'Q : E' ≤ suzFiveQ := by
    rintro _ ⟨e, he, rfl⟩
    exact Subgroup.mem_subgroupOf.1 (hk ⟨e, hEP he⟩ (Subgroup.mem_subgroupOf.2 he))
  have hE'card : Nat.card E' = 25 := by
    rw [hE', Subgroup.card_map_of_injective (MulAut.conj kP).injective, hE]
  have hE'eq : E' = suzFiveQ :=
    Subgroup.eq_of_le_of_card_ge hE'Q (by rw [hE'card, suzFiveQ_spec.2.1])
  set s' := kP * s * kP⁻¹ with hs'
  have hs'M : s' ∈ suzM := suzM.mul_mem (suzM.mul_mem k.2 hs) (suzM.inv_mem k.2)
  have hcomm' : ∀ e ∈ E', e * s' = s' * e := by
    rintro _ ⟨e, he, rfl⟩
    have := hcomm e he
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hs']
    calc kP * e * kP⁻¹ * (kP * s * kP⁻¹) = kP * (e * s) * kP⁻¹ := by group
      _ = kP * (s * e) * kP⁻¹ := by rw [this]
      _ = kP * s * kP⁻¹ * (kP * e * kP⁻¹) := by group
  have hx0 : suzFiveLine 0 ∈ E' := by
    rw [hE'eq]
    exact suzFiveLine_mem_Q 0
  have hx1 : suzFiveLine 1 ∈ E' := by
    rw [hE'eq]
    exact suzFiveLine_mem_Q 1
  have hC0 : suzFiveC 0 = Subgroup.centralizer {suzFiveLine 0} ⊓ suzT := suzFiveC_eq (by norm_num)
  have hs'C : s' ∈ suzFiveC 0 := by
    rw [hC0]
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 (hcomm' _ hx0).symm,
      suzM_le_suzT hs'M⟩
  obtain ⟨j, hj, hjrep⟩ := exists_rep_of_mem_C hs'C
  have hs'3 : s' ^ 3 = 1 := by
    have := pow_orderOf_eq_one s'
    rwa [hs', Monster.GMS.orderOf_conj_aux, hs3] at this
  have hs'1 : s' ≠ 1 := fun h1 => by
    have : orderOf s' = 3 := by rw [hs', Monster.GMS.orderOf_conj_aux, hs3]
    rw [h1, orderOf_one] at this
    omega
  exact fuse_facts.2.2.2.2.2 j hj s' hjrep hs'3 hs'1 (hcomm' _ hx1).symm

theorem not_25_dvd_centralizer {s : Equiv.Perm (Fin 1782)} (hs : s ∈ suzM)
    (hs3 : orderOf s = 3) :
    ¬ 25 ∣ Nat.card (Subgroup.centralizer ({s} : Set (Equiv.Perm (Fin 1782))) ⊓ suzM :
      Subgroup (Equiv.Perm (Fin 1782))) := by
  intro hd
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set C : Subgroup (Equiv.Perm (Fin 1782)) := Subgroup.centralizer ({s} : Set _) ⊓ suzM with hC
  obtain ⟨E, hE⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥C) 5 (n := 2) (by simpa using hd)
  refine no_order25_centralized hs hs3 (E := E.map C.subtype) ?_ ?_ ?_
  · rintro _ ⟨e, -, rfl⟩
    exact (Subgroup.mem_inf.1 e.2).2
  · rw [Subgroup.card_map_of_injective C.subtype_injective, hE]
    norm_num
  · rintro _ ⟨e, -, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 e.2).1

theorem classes_of_order_three {s : Equiv.Perm (Fin 1782)} (hs : s ∈ suzM)
    (hs3 : orderOf s = 3) :
    ¬ 5 ∣ Nat.card (Subgroup.centralizer ({s} : Set (Equiv.Perm (Fin 1782))) ⊓ suzM :
      Subgroup (Equiv.Perm (Fin 1782))) ∨
    (∃ k ∈ suzM, k * xA * k⁻¹ = s) ∨ (∃ k ∈ suzM, k * yPerm * k⁻¹ = s) := by
  by_cases h5 : 5 ∣ Nat.card (Subgroup.centralizer ({s} : Set (Equiv.Perm (Fin 1782))) ⊓ suzM :
      Subgroup (Equiv.Perm (Fin 1782)))
  · right
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Subgroup.centralizer ({s} :
      Set (Equiv.Perm (Fin 1782))) ⊓ suzM : Subgroup (Equiv.Perm (Fin 1782)))) 5 h5
    have hxc := Subgroup.mem_inf.1 x.2
    have hg5 : orderOf (x : Equiv.Perm (Fin 1782)) = 5 := by rw [Subgroup.orderOf_coe]; exact hx
    obtain ⟨h, hh, i, hi⟩ := exists_conj_into_C hs hxc.2 hg5
      (Subgroup.mem_centralizer_singleton_iff.1 hxc.1)
    obtain ⟨j, hj, hjrep⟩ := exists_rep_of_mem_C hi
    have hs'3 : (h * s * h⁻¹) ^ 3 = 1 := by
      have := pow_orderOf_eq_one (h * s * h⁻¹)
      rwa [Monster.GMS.orderOf_conj_aux, hs3] at this
    have hs'1 : h * s * h⁻¹ ≠ 1 := fun h1 => by
      have : orderOf (h * s * h⁻¹) = 3 := by rw [Monster.GMS.orderOf_conj_aux, hs3]
      rw [h1, orderOf_one] at this
      omega
    obtain ⟨n, hn, hcase⟩ := fuse_facts.2.2.2.2.1 i i.2 j hj _ hjrep hs'3 hs'1
    have hnh : (n * h)⁻¹ * (n * (h * s * h⁻¹) * n⁻¹) * (n * h) = s := by group
    have hnhM : (n * h)⁻¹ ∈ suzM := suzM.inv_mem (suzM.mul_mem hn hh)
    rcases hcase with hc | hc
    · left
      refine ⟨(n * h)⁻¹, hnhM, ?_⟩
      rw [← hnh, hc]
      group
    · right
      refine ⟨(n * h)⁻¹, hnhM, ?_⟩
      rw [← hnh, hc]
      group
  · exact Or.inl h5


end Classes

section YClass


theorem yPerm_ord : orderOf yPerm = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime yPerm_pow RankThree.PartTwo.Sec4.RonanK432.suz_yPerm_ne_one

theorem card_Cy : Nat.card (Subgroup.centralizer ({yPerm} : Set (Equiv.Perm (Fin 1782))) ⊓
    suzM : Subgroup (Equiv.Perm (Fin 1782))) = 3 ^ 1 * 1080 := by
  rw [← (Cy_eq).1, (Cy_eq).2]
  norm_num


end YClass

section Main


theorem pairEqCheckG_sound {xA : Array ℕ} {X : Equiv.Perm (Fin 1782)} (hX : Rep 1782 xA X)
    {gs : Array (Array ℕ)} {fuel N : ℕ} (h : pairEqCheckG (levels ()) xA gs fuel N = true) :
    ∃ g₁ g₂ : Equiv.Perm (Fin 1782), g₁ ∈ suzM ∧ g₂ ∈ suzM ∧ g₁ * X = X * g₁ ∧
      g₂ * X = X * g₂ ∧ orderOf g₁ = 5 ∧ orderOf g₂ = 5 ∧
      Nat.card (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 1782)))) = N := by
  simp only [pairEqCheckG, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsz, hall⟩, henum, hN⟩ := h
  have hspec := enumOK_spec CertificateChecks.KernelSpor.S8147.keys_lt henum
  have hcard : Nat.card (Subgroup.closure (permsA 1782 gs)) =
      (enumBfs 1782 gs suzFiveKeys fuel).pts.size := hspec.2.1
  have hone : ∀ k, k < 2 → orderOf (permOfArr 1782 gs[k]!) = 5 ∧ permOfArr 1782 gs[k]! ∈ suzM ∧
      permOfArr 1782 gs[k]! * X = X * permOfArr 1782 gs[k]! := by
    intro k hk
    have := allLt_spec hall hk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨hok, hcm⟩, hpow⟩, hne⟩ := this
    obtain ⟨hrep, hmem⟩ := okP_spec hok
    refine ⟨?_, hmem, (commA_iff hrep hX).1 hcm⟩
    have h5 : permOfArr 1782 gs[k]! ^ 5 = 1 :=
      (eqA_iff (CFSG.Monster.B.Mathieu.rep_powArr hrep 5) rep_idA).1 hpow
    have h1 : permOfArr 1782 gs[k]! ≠ 1 := fun h1 => by
      rw [(eqA_iff hrep rep_idA).2 h1] at hne
      exact absurd hne (by decide)
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact orderOf_eq_prime h5 h1
  obtain ⟨o0, m0, c0⟩ := hone 0 (by norm_num)
  obtain ⟨o1, m1, c1⟩ := hone 1 (by norm_num)
  refine ⟨_, _, m0, m1, c0, c1, o0, o1, ?_⟩
  have hs : Subgroup.closure (permsA 1782 gs) = Subgroup.closure ({permOfArr 1782 gs[0]!,
      permOfArr 1782 gs[1]!} : Set (Equiv.Perm (Fin 1782))) := by rw [permsA_two hsz]
  rw [← hs, hcard]
  exact hN


theorem pair_xA :
    ∃ g₁ g₂ : Equiv.Perm (Fin 1782), g₁ ∈ suzM ∧ g₂ ∈ suzM ∧ g₁ * xA = xA * g₁ ∧
      g₂ * xA = xA * g₂ ∧ orderOf g₁ = 5 ∧ orderOf g₂ = 5 ∧
      Nat.card (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 1782)))) = 405 := by
  have h := CertificateChecks.KernelSuzPump.pair_ok
  unfold pairEqCheck at h
  exact pairEqCheckG_sound fuse_facts.1 h

theorem xA_ord : orderOf xA = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime fuse_facts.2.2.1 fuse_facts.2.2.2.1

theorem l3Excl_suz : L3Excl (Nat.card ↥suzM) 5 4 := by
  rw [CFSG.Sporadic.SuzOddCore.suzM_card]
  exact l3Excl_448345497600_5_4

theorem noL3Comp_xA :
    NoL3Comp (Subgroup.centralizer ({xA} : Set (Equiv.Perm (Fin 1782))) ⊓ suzM) := by
  obtain ⟨g₁, g₂, h₁, h₂, c₁, c₂, o₁, o₂, hcard⟩ := pair_xA
  refine noL3Comp_of_prime_pair (P := suzM) inf_le_right (q := 5) (k := 4) (by norm_num)
    (by norm_num) l3Excl_suz ?_ ⟨g₁, ?_, g₂, ?_, o₁, o₂, ?_⟩
  · rw [show (5 : ℕ) ^ 2 = 25 by norm_num]
    exact not_25_dvd_centralizer fuse_facts.2.1 xA_ord
  · exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 c₁, h₁⟩
  · exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 c₂, h₂⟩
  · rw [hcard]
    norm_num

theorem noL3Comp_y :
    NoL3Comp (Subgroup.centralizer ({yPerm} : Set (Equiv.Perm (Fin 1782))) ⊓ suzM) := by
  refine noL3Comp_of_noDvd ?_
  rw [card_Cy]
  exact noL3Dvd_3240

end Main

end SuzCopy

theorem sporL3DownInner_Suz
    (hbr : SporadicBridges) : SporL3DownInner .Suz := by
  have : Finite ↥suzM := Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.SuzOddCore.suzM_card]; norm_num)
  have hM : Nonempty (↥suzM ≃* (TauCeti.CFSGIndex.sporadic .Suz).Group) :=
    ⟨suzEquivM.symm.trans (hbr .Suz).some⟩
  refine sporL3DownInner_of_perm_comp (G := Equiv.Perm (Fin 1782)) suzM hM
    (by rw [CFSG.Sporadic.SuzOddCore.suzM_card]; exact noL3Eq_448345497600) ?_
  intro x hx hx3
  rcases SuzCopy.classes_of_order_three hx hx3 with h5 | ⟨k, hk, hkx⟩ | ⟨k, hk, hky⟩
  · exact noL3Comp_of_not_dvd_sub inf_le_right (by norm_num) (by norm_num) SuzCopy.l3Excl_suz h5
  · have := noL3Comp_conj_class (P := suzM) (SuzCopy.fuse_facts.2.2.1) hk (e := 1) (Or.inl rfl)
      SuzCopy.noL3Comp_xA
    rwa [pow_one, hkx] at this
  · have := noL3Comp_conj_class (P := suzM) yPerm_pow hk (e := 1) (Or.inl rfl) SuzCopy.noL3Comp_y
    rwa [pow_one, hky] at this

end CFSG.HardMathSupport.Solomon.Coordinator.YS08
