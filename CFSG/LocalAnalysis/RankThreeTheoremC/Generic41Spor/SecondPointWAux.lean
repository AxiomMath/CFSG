module

import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.CenterCard
import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2K0
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Open.RankThreeDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
  (card_inf_centralizer_of_nonabelian_card_p_cube card_center_of_nonabelian_card_p_cube)

variable {G : Type} [Group G] [Finite G]

theorem spw_central_mem_commutator {p : ℕ} [Fact p.Prime] {P T : Subgroup G} (hTP : T ≤ P)
    (hTcard : Nat.card T = p ^ 3) (hTnab : ¬ IsMulCommutative T) {t : G} (htT : t ∈ T)
    (htc : ∀ s ∈ T, t * s = s * t) : t ∈ ⁅P, P⁆ := by
  have hp : p.Prime := Fact.out
  obtain ⟨s, hs, r, hr, hw1, hwc⟩ := Generic49U3.exists_noncomm_commutator_central hTcard hTnab
  set w : G := s * r * s⁻¹ * r⁻¹ with hw
  have hwT : w ∈ T := T.mul_mem (T.mul_mem (T.mul_mem hs hr) (T.inv_mem hs)) (T.inv_mem hr)
  have hwP : w ∈ ⁅P, P⁆ := Subgroup.commutator_mem_commutator (hTP hs) (hTP hr)
  have hZc := card_inf_centralizer_of_nonabelian_card_p_cube hTcard hTnab
  have hwZ : w ∈ T ⊓ Subgroup.centralizer (T : Set G) :=
    ⟨hwT, Subgroup.mem_centralizer_iff.2 fun u hu => hwc u hu⟩
  have htZ : t ∈ T ⊓ Subgroup.centralizer (T : Set G) :=
    ⟨htT, Subgroup.mem_centralizer_iff.2 fun u hu => (htc u hu).symm⟩
  have hwo : orderOf w = p := by
    have hdvd : orderOf w ∣ p := by
      have := orderOf_dvd_natCard (⟨w, hwZ⟩ : ↥(T ⊓ Subgroup.centralizer (T : Set G)))
      rw [hZc] at this
      rwa [Subgroup.orderOf_mk] at this
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
    · exact absurd (orderOf_eq_one_iff.1 h1) hw1
    · exact h1
  have hzw : zpowers w = T ⊓ Subgroup.centralizer (T : Set G) :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hwZ) (by rw [Nat.card_zpowers, hwo, hZc])
  have htw : t ∈ zpowers w := by rw [hzw]; exact htZ
  exact (zpowers_le.2 hwP) htw

omit [Finite G] in
theorem spw_mem_of_centralizes {p : ℕ} [Fact p.Prime] (P : Sylow p G) {x : G} (hxp : x ^ p = 1)
    (hxC : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G)) : x ∈ (P : Subgroup G) := by
  have hcomm : ∀ a ∈ (P : Subgroup G), ∀ b ∈ zpowers x, a * b = b * a := by
    intro a ha b hb
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hb
    have h1 : Commute a x := Subgroup.mem_centralizer_singleton_iff.mp (hxC ha)
    exact (h1.zpow_right k).eq
  have hH : IsPGroup p ↥((P : Subgroup G) ⊔ zpowers x) := by
    intro g
    obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_of_mem_sup_of_comm hcomm g.2
    obtain ⟨k, hk⟩ := P.isPGroup ⟨a, ha⟩
    have hak : a ^ p ^ k = 1 := congrArg Subtype.val hk
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hb
    have hbp : (x ^ i) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp, one_zpow]
    refine ⟨k + 1, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, hab, Commute.mul_pow (show Commute a (x ^ i) from hcomm a ha _ hb)]
    have e1 : a ^ p ^ (k + 1) = 1 := by rw [pow_succ, pow_mul, hak, one_pow]
    have e2 : (x ^ i) ^ p ^ (k + 1) = 1 := by
      rw [pow_succ, mul_comm, pow_mul, hbp, one_pow]
    rw [e1, e2, mul_one]
    rfl
  have heq := P.maximal_isPGroup.le_of_ge hH le_sup_left
  have hx : x ∈ (P : Subgroup G) ⊔ zpowers x := Subgroup.mem_sup_right (mem_zpowers x)
  exact heq hx

theorem spw_inf_zpowers_eq_bot {p : ℕ} [Fact p.Prime] {T : Subgroup G} {y : G} (hyo : orderOf y = p)
    (hyT : y ∉ T) : T ⊓ zpowers y = ⊥ := by
  have hdvd : Nat.card ↥(T ⊓ zpowers y) ∣ p := by
    have := Subgroup.card_dvd_of_le (inf_le_right : T ⊓ zpowers y ≤ zpowers y)
    rwa [Nat.card_zpowers, hyo] at this
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd with h1 | h1
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    apply hyT
    have heq : T ⊓ zpowers y = zpowers y :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [Nat.card_zpowers, hyo, h1])
    have : y ∈ T ⊓ zpowers y := by rw [heq]; exact mem_zpowers y
    exact this.1

@[expose] def NormalizerPowers (p : ℕ) (K : Type) [Group K] [Finite K] : Prop :=
  ∀ S : Sylow p K, ∀ t ∈ (S : Subgroup K), t ≠ 1 → ∀ k : ℕ, ¬ p ∣ k →
    ∃ n ∈ normalizer ((S : Subgroup K) : Set K), n * t * n⁻¹ = t ^ k

theorem spw_exists_rho {p : ℕ} {C J : Subgroup G} (hCN : C ≤ Subgroup.normalizer (J : Set G))
    {Q : Type} [Group Q] (ψ : ↥J →* Q) (hψ : Function.Surjective ψ)
    (hker : ψ.ker = (rankThreePrimeCore p J).subgroupOf J) :
    ∃ ρ : ↥C →* MulAut Q, ∀ (c : ↥C) (j : ↥J) (hj : (c : G) * (j : G) * (c : G)⁻¹ ∈ J),
      ρ c (ψ j) = ψ ⟨(c : G) * (j : G) * (c : G)⁻¹, hj⟩ := by
  obtain ⟨ι, hι⟩ := sps_conj_hom J C hCN
  have hOker : ∀ j : J, ψ j = 1 ↔ (j : G) ∈ rankThreePrimeCore p J := by
    intro j
    rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hιker : ∀ (c : ↥C) (j : J), ψ j = 1 → ψ (ι c j) = 1 := by
    intro c j hj
    rw [hOker] at hj ⊢
    rw [hι]
    exact Generic49U3.core_conj_aux (hCN c.2) hj
  obtain ⟨θ, hθ⟩ := sps_descent ψ hψ ι hιker
  refine ⟨θ, fun c j hj => ?_⟩
  rw [hθ]
  congr 1
  exact Subtype.ext (hι c j)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
