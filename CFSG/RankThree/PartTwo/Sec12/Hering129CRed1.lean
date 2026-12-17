module

import CFSG.GroupTheory.QuasisimpleCommutingProductBound
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.RankThree.LocalRank.PrimeComplementCentralizesNormal
import CFSG.RankThree.PartTwo.KFacts.KS116Lin
import Certificates.Data.ExceptionalSL3

public section

namespace CFSG.RankThree.PartTwo.Sec12

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo

namespace Hering129C

theorem isSubnormal_subgroupOf_subgroupOf {Z : Type*} [Group Z] {H N K : Subgroup Z}
    (hNK : N ≤ K) (h : (H.subgroupOf N).IsSubnormal) :
    ((H.subgroupOf K).subgroupOf (N.subgroupOf K)).IsSubnormal := by
  let e := Subgroup.subgroupOfEquivOfLe hNK
  have h1 := h.comap (e : N.subgroupOf K →* N)
  have h2 : (H.subgroupOf N).comap (e : N.subgroupOf K →* N) =
      (H.subgroupOf K).subgroupOf (N.subgroupOf K) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    exact Iff.rfl
  rwa [h2] at h1

theorem eq_one_of_pow_three_pow_of_mem {Y : Type*} [Group Y] [Finite Y] {N : Subgroup Y}
    (hN : ¬ 3 ∣ Nat.card N) {x : Y} (hxN : x ∈ N) {r : ℕ} (hx : x ^ 3 ^ r = 1) : x = 1 := by
  have h1 : orderOf x ∣ 3 ^ r := orderOf_dvd_of_pow_eq_one hx
  have h2 : orderOf x ∣ Nat.card N := by
    rw [← Subgroup.orderOf_mk x hxN]
    exact orderOf_dvd_natCard _
  have hcop : Nat.Coprime (3 ^ r) (Nat.card N) :=
    Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hN)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem exists_three_part_lift {Y Z : Type*} [Group Y] [Finite Y] [Group Z] (ψ : Y →* Z) {y : Y}
    (hy : ψ y ^ 3 = 1) :
    ∃ s ∈ Subgroup.zpowers y, (∃ r : ℕ, s ^ 3 ^ r = 1) ∧ ψ s = ψ y := by
  obtain ⟨r, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y).ne' 3 (by norm_num)
  refine ⟨y ^ (m * m), Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _, ⟨r, ?_⟩, ?_⟩
  · rw [← pow_mul, show m * m * 3 ^ r = (3 ^ r * m) * m by ring, ← hn, pow_mul,
      pow_orderOf_eq_one, one_pow]
  · have hmm : m * m % 3 = 1 := by
      have : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases this with h | h <;> simp [Nat.mul_mod, h]
    rw [map_pow, ← Nat.div_add_mod (m * m) 3, hmm, pow_add, pow_mul, hy, one_pow, one_mul,
      pow_one]

theorem eq_one_of_mk_eq_one {Y : Type*} [Group Y] [Finite Y] (N : Subgroup Y) [N.Normal]
    (hN : ¬ 3 ∣ Nat.card N) {x : Y} (hx : x ^ 3 = 1) (h : QuotientGroup.mk' N x = 1) :
    x = 1 := by
  have := (QuotientGroup.eq_one_iff x).mp h
  simpa using eq_one_of_pow_three_pow_of_mem hN this (r := 1) (by simpa using hx)

theorem orderOf_mk_eq_three {Y : Type*} [Group Y] [Finite Y] (N : Subgroup Y) [N.Normal]
    (hN : ¬ 3 ∣ Nat.card N) {x : Y} (hx : x ^ 3 = 1) (hx1 : x ≠ 1) :
    orderOf (QuotientGroup.mk' N x) = 3 := by
  refine orderOf_eq_prime ?_ ?_
  · rw [← map_pow, hx, map_one]
  · intro h
    exact hx1 (eq_one_of_mk_eq_one N hN hx h)

theorem mem_of_maximal_elemAbelian {Y : Type*} [Group Y] {A : Subgroup Y}
    (hA : CFSG.Assembly.IsElemAbelian 3 A)
    (hmax : ∀ B : Subgroup Y, CFSG.Assembly.IsElemAbelian 3 B → A ≤ B → B = A) {t : Y}
    (ht3 : t ^ 3 = 1) (ht : ∀ d ∈ A, d * t = t * d) : t ∈ A := by
  have h := hmax _ (Sec8.Item82OneProof.isElemAbelian_sup_zpowers hA ht3 ht) le_sup_left
  rw [← h]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers t)


theorem exists_zpow_mul_of_mem_sup_commute {Y : Type*} [Group Y] [Finite Y] {E F : Subgroup Y}
    {x : Y} (hEdec : E = Subgroup.zpowers x ⊔ F) (hxF : ∀ f ∈ F, x * f = f * x) :
    ∀ e ∈ E, ∃ k : ℤ, ∃ f ∈ F, e = x ^ k * f := by
  intro e he
  obtain ⟨-, hset⟩ := CFSG.GroupTheory.card_sup_mul_card_inf_of_commute
    (Subgroup.zpowers x) F (fun u hu v hv => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact (Commute.zpow_left (hxF v hv) k).eq)
  have he' : e ∈ ((Subgroup.zpowers x ⊔ F : Subgroup Y) : Set Y) := hEdec ▸ he
  rw [hset] at he'
  obtain ⟨u, hu, f, hf, rfl⟩ := he'
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact ⟨k, f, hf, rfl⟩

end Hering129C

end CFSG.RankThree.PartTwo.Sec12
