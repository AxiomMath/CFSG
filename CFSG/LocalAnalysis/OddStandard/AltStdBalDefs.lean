module

public import CFSG.LocalAnalysis.OddStandard.Children
public import CFSG.GroupTheory.PCore.Defs

public section

namespace CFSG.OddStandard.AltStdBal

open Subgroup CFSG.Open

theorem two_dvd_card_sylow {K : Type*} [Group K] [Finite K] (hK : Even (Nat.card K))
    (S : Sylow 2 K) : 2 ∣ Nat.card S := by
  obtain ⟨a, ha⟩ := S.isPGroup.exists_card_eq
  rcases a with _ | a
  · exfalso
    have h1 : Nat.card S = 1 := by simpa using ha
    have hbot : (S : Subgroup K) = ⊥ := Subgroup.card_eq_one.mp h1
    have hidx := S.not_dvd_index
    rw [hbot, Subgroup.index_bot] at hidx
    exact hidx (even_iff_two_dvd.mp hK)
  · rw [ha, pow_succ]
    exact dvd_mul_left 2 _

theorem card_eq_two_or_four_le {K : Type*} [Group K] [Finite K] (hK : Even (Nat.card K))
    (S : Sylow 2 K) : Nat.card S = 2 ∨ 4 ≤ Nat.card S := by
  obtain ⟨a, ha⟩ := S.isPGroup.exists_card_eq
  have h2 := two_dvd_card_sylow hK S
  rcases a with _ | _ | a
  · exfalso
    rw [ha] at h2
    norm_num at h2
  · left
    simpa using ha
  · right
    rw [ha]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

structure Setting (G : Type) [Group G] [Finite G] (L : Subgroup G) (n : ℕ) : Prop where
  std : StandardSetting G L
  hn : 8 ≤ n
  iso : Nonempty (L ≃* alternatingGroup (Fin n))
  cyc : ∃ S : Sylow 2 (centralizer (L : Set G)), IsCyclic (S : Subgroup (centralizer (L : Set G)))
  bal : ∀ y : G, orderOf y = 2 → CFSG.oddCore (centralizer ({y} : Set G)) = ⊥

structure Cyc {G : Type} [Group G] [Finite G] (L : Subgroup G) (Q : Subgroup G) (z : G) :
    Prop where
  le : Q ≤ centralizer (L : Set G)
  pgroup : IsPGroup 2 Q
  odd_index : ¬ 2 ∣ Q.relIndex (centralizer (L : Set G))
  cyclic : IsCyclic Q
  order : orderOf z = 2
  mem : z ∈ Q

@[expose] def AltStdBalancedOrder2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L : Subgroup G), StandardSetting G L →
    ∀ n : ℕ, 8 ≤ n → Nonempty (L ≃* alternatingGroup (Fin n)) →
      ∀ S : Sylow 2 (centralizer (L : Set G)),
        IsCyclic (S : Subgroup (centralizer (L : Set G))) → Nat.card S = 2 →
          (∀ z : G, orderOf z = 2 → CFSG.oddCore (centralizer ({z} : Set G)) = ⊥) → False

@[expose] def AltStdBalancedBig : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L : Subgroup G), StandardSetting G L →
    ∀ n : ℕ, 8 ≤ n → Nonempty (L ≃* alternatingGroup (Fin n)) →
      ∀ S : Sylow 2 (centralizer (L : Set G)),
        IsCyclic (S : Subgroup (centralizer (L : Set G))) → 4 ≤ Nat.card S →
          (∀ z : G, orderOf z = 2 → CFSG.oddCore (centralizer ({z} : Set G)) = ⊥) → False

end CFSG.OddStandard.AltStdBal

end

namespace CFSG.OddStandard.AltStdCycTwo
open Subgroup
open AltStdBal
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {Q : Subgroup G} {z : G}

public theorem mem_zpowers_of_two_pow (d : Cyc L Q z) (hQ2 : Nat.card Q = 2) {c : G}
    (hc : c ∈ centralizer (L : Set G) ⊓ centralizer ({z} : Set G)) {k : ℕ}
    (hck : c ^ 2 ^ k = 1) : c ∈ zpowers z := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M := centralizer (L : Set G) ⊓ centralizer ({z} : Set G) with hM
  have hQz : zpowers z = Q := Subgroup.eq_of_le_of_card_ge (zpowers_le.2 d.mem)
    (by rw [hQ2, Nat.card_zpowers, d.order])
  have hQM : Q ≤ M := by
    rw [← hQz, zpowers_le]
    exact ⟨d.le d.mem, mem_centralizer_singleton_iff.2 rfl⟩
  have hMK : M ≤ centralizer (L : Set G) := inf_le_left
  have hi : ¬ 2 ∣ (Q.subgroupOf M).index := by
    intro h2
    apply d.odd_index
    exact h2.trans (Dvd.intro _ (relIndex_mul_relIndex Q M (centralizer (L : Set G)) hQM hMK))
  have hQp : IsPGroup 2 (Q.subgroupOf M) := d.pgroup.of_equiv (subgroupOfEquivOfLe hQM).symm
  have hQn : (Q.subgroupOf M).Normal := by
    refine ⟨fun q hq m => ?_⟩
    have hq' : (q : G) ∈ zpowers z := by rw [hQz]; exact hq
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hq'
    have hmz : (m : G) * z = z * m := (mem_centralizer_singleton_iff.1 m.2.2)
    have hcomm : (m : G) * q = q * m := by
      rw [← hj]
      exact ((Commute.zpow_right (show Commute (m : G) z from hmz) j)).eq
    show (m : G) * q * (m : G)⁻¹ ∈ Q
    rw [hcomm, mul_inv_cancel_right]
    exact hq
  let S : Sylow 2 M := hQp.toSylow hi
  have hSeq : (S : Subgroup M) = Q.subgroupOf M := IsPGroup.toSylow_coe hQp hi
  have hSn : (S : Subgroup M).Normal := by rw [hSeq]; exact hQn
  let c' : M := ⟨c, hc⟩
  have hc'k : c' ^ 2 ^ k = 1 := Subtype.ext (by simpa using hck)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hc'k)
  have hcp : IsPGroup 2 (zpowers c') := IsPGroup.of_card (by rw [Nat.card_zpowers, hj])
  have := hSn
  have hsup : IsPGroup 2 ((S : Subgroup M) ⊔ zpowers c' : Subgroup M) :=
    S.isPGroup.to_sup_of_normal_left hcp
  have heq : (S : Subgroup M) ⊔ zpowers c' ≤ (S : Subgroup M) :=
    S.maximal_isPGroup.2 hsup le_sup_left
  have hcS : c' ∈ (S : Subgroup M) :=
    heq ((le_sup_right : zpowers c' ≤ (S : Subgroup M) ⊔ zpowers c') (mem_zpowers c'))
  rw [hSeq] at hcS
  have : c ∈ Q := hcS
  rw [← hQz] at this
  exact this

end CFSG.OddStandard.AltStdCycTwo
