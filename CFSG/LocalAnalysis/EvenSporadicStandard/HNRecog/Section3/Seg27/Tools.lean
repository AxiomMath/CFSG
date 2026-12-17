module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

theorem seg27_exists_orderOf_prime {G : Type*} [Group G] [Finite G] (A : Subgroup G) {p : ℕ}
    (hp : p.Prime) (h : p ∣ Nat.card A) : ∃ g ∈ A, orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p h
  exact ⟨(x : G), x.2, by rw [Subgroup.orderOf_coe, hx]⟩

theorem seg27_exists_orderOf_two {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    (h : 2 ∣ Nat.card A) : ∃ g ∈ A, orderOf g = 2 :=
  seg27_exists_orderOf_prime A Nat.prime_two h

theorem seg27_conj_mem_of_card_eq_two_mul {G : Type*} [Group G] [Finite G] {X S : Subgroup G}
    (hXS : X ≤ S) (hc : Nat.card S = 2 * Nat.card X) {s x : G} (hs : s ∈ S) (hx : x ∈ X) :
    s * x * s⁻¹ ∈ X := by
  have hnorm : (X.subgroupOf S).Normal := Quasithin.J4M2.normal_subgroupOf_of_card_eq_two_mul hXS hc
  have hmem : (⟨x, hXS hx⟩ : ↥S) ∈ X.subgroupOf S := Subgroup.mem_subgroupOf.mpr hx
  have hconj := hnorm.conj_mem (⟨x, hXS hx⟩ : ↥S) hmem (⟨s, hs⟩ : ↥S)
  simpa using Subgroup.mem_subgroupOf.mp hconj

private lemma seg27_sylow_five_subsingleton {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 45) : Subsingleton (Sylow 5 G) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have : (P : Subgroup G).FiniteIndex := inferInstance
  have : Finite (Sylow 5 G) := Sylow.finite_of_finiteIndex P
  set n := Nat.card (Sylow 5 G) with hn
  have hmod : n % 5 = 1 := by
    have := card_sylow_modEq_one 5 G
    rw [← hn] at this
    simpa [Nat.ModEq] using this
  have hdvd45 : n ∣ 45 := by
    rw [hn, Sylow.card_eq_index_normalizer P, ← h]
    exact Subgroup.index_dvd_card _
  have h5n : ¬ 5 ∣ n := by
    intro hd
    have h0 : n % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [h0] at hmod
    norm_num at hmod
  have hcop : Nat.Coprime n 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5n).symm
  have hdvd9 : n ∣ 9 := by
    have h45 : (45 : ℕ) = 9 * 5 := by norm_num
    rw [h45] at hdvd45
    exact (hcop.dvd_mul_right).mp hdvd45
  have hnle : n ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd9
  have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hdvd9 (by norm_num)
  have hn1le : 1 ≤ n := hnpos
  have hn1 : n = 1 := by
    interval_cases n <;> omega
  exact (Nat.card_eq_one_iff_unique.mp (by rw [← hn]; exact hn1)).1

private lemma seg27_sylow_three_subsingleton {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 45) : Subsingleton (Sylow 3 G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 G := default
  have : (Q : Subgroup G).FiniteIndex := inferInstance
  have : Finite (Sylow 3 G) := Sylow.finite_of_finiteIndex Q
  set n := Nat.card (Sylow 3 G) with hn
  have hmod : n % 3 = 1 := by
    have := card_sylow_modEq_one 3 G
    rw [← hn] at this
    simpa [Nat.ModEq] using this
  have hdvd45 : n ∣ 45 := by
    rw [hn, Sylow.card_eq_index_normalizer Q, ← h]
    exact Subgroup.index_dvd_card _
  have h3n : ¬ 3 ∣ n := by
    intro hd
    have h0 : n % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [h0] at hmod
    norm_num at hmod
  have hcop : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3n).symm
  have hdvd15 : n ∣ 15 := by
    have h45 : (45 : ℕ) = 15 * 3 := by norm_num
    rw [h45] at hdvd45
    exact (hcop.dvd_mul_right).mp hdvd45
  have hnle : n ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd15
  have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hdvd15 (by norm_num)
  have hn1le : 1 ≤ n := hnpos
  have hn1 : n = 1 := by
    interval_cases n <;> omega
  exact (Nat.card_eq_one_iff_unique.mp (by rw [← hn]; exact hn1)).1

theorem seg27_exists_orderOf_fifteen {G : Type*} [Group G] [Finite G] (h : Nat.card G = 45) :
    ∃ g : G, orderOf g = 15 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Subsingleton (Sylow 5 G) := seg27_sylow_five_subsingleton h
  have : Subsingleton (Sylow 3 G) := seg27_sylow_three_subsingleton h
  let P : Sylow 5 G := default
  let Q : Sylow 3 G := default
  have hPnorm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have hQnorm : (Q : Subgroup G).Normal := Sylow.normal_of_subsingleton Q
  have hdisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    IsPGroup.disjoint_of_ne 5 3 (by norm_num) P.1 Q.1 P.isPGroup Q.isPGroup
  have hbot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := disjoint_iff.mp hdisj
  have h5dvd : 5 ∣ Nat.card (P : Subgroup G) := P.dvd_card_of_dvd_card (by rw [h]; norm_num)
  obtain ⟨y, hyP, hy5⟩ := seg27_exists_orderOf_prime (P : Subgroup G) Nat.prime_five h5dvd
  have h3dvd : 3 ∣ Nat.card (Q : Subgroup G) := Q.dvd_card_of_dvd_card (by rw [h]; norm_num)
  obtain ⟨x, hxQ, hx3⟩ := seg27_exists_orderOf_prime (Q : Subgroup G) Nat.prime_three h3dvd
  have hcP : x * y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) := by
    have h1 : x * y * x⁻¹ ∈ (P : Subgroup G) := hPnorm.conj_mem y hyP x
    exact mul_mem h1 (inv_mem hyP)
  have hcQ : x * y * x⁻¹ * y⁻¹ ∈ (Q : Subgroup G) := by
    have h2 : y * x⁻¹ * y⁻¹ ∈ (Q : Subgroup G) := hQnorm.conj_mem x⁻¹ (inv_mem hxQ) y
    have h3 : x * (y * x⁻¹ * y⁻¹) ∈ (Q : Subgroup G) := mul_mem hxQ h2
    simpa [mul_assoc] using h3
  have hc : x * y * x⁻¹ * y⁻¹ = 1 := by
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hcP, hcQ⟩
    rw [hbot] at hmem
    simpa using hmem
  have hcomm : Commute x y := by
    have h1 : (x * y) * (y * x)⁻¹ = 1 := by simpa [mul_inv_rev, mul_assoc] using hc
    exact mul_inv_eq_one.mp h1
  refine ⟨x * y, ?_⟩
  calc orderOf (x * y) = orderOf x * orderOf y :=
        hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx3, hy5]; norm_num)
    _ = 15 := by rw [hx3, hy5]

private lemma seg27_mem_cycleType_of_prime_dvd_order {g : Equiv.Perm (Fin 6)} {p : ℕ}
    (hp : p.Prime) (hp15 : p ∣ 15) (hp35 : p = 3 ∨ p = 5) (h15 : orderOf g = 15) :
    ∃ n ∈ g.cycleType, p ∣ n := by
  by_contra hcon
  push Not at hcon
  have hct : g.cycleType.lcm = 15 := by rw [Equiv.Perm.lcm_cycleType, h15]
  have hdiv : g.cycleType.lcm ∣ 15 / p :=
    Multiset.lcm_dvd.2 fun n hn => by
      have hdvd15 : n ∣ 15 := by
        simpa [h15] using Equiv.Perm.dvd_of_mem_cycleType hn
      have hnp : ¬ p ∣ n := hcon n hn
      have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have h15eq : (15 : ℕ) = (15 / p) * p := (Nat.div_mul_cancel hp15).symm
      rw [h15eq] at hdvd15
      exact (hcop.dvd_mul_right).mp hdvd15
  rw [hct] at hdiv
  rcases hp35 with rfl | rfl
  · norm_num at hdiv
  · norm_num at hdiv

end CFSG.EvenSporadicStandard.HNRecog.Section3
