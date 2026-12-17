module

public import CFSG.GroupTheory.QuasiDihedralFusion.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import Lean.Elab.Tactic.Omega.MinNatAbs

namespace CFSG.Semidihedral.AllPrime
open CFSG.QuasiDihedralFusion

public theorem qdd_three_dvd_automizerIndex_of {K : Type*} [Group K] [Finite K]
    {T : Subgroup K} {g : K} (hg : g ∈ Subgroup.normalizer (T : Set K))
    (h3 : g ^ 3 ∈ Subgroup.centralizer (T : Set K))
    (h1 : g ∉ Subgroup.centralizer (T : Set K)) : 3 ∣ automizerIndex T := by
  set Nt := Subgroup.normalizer (T : Set K)
  set Ct := Subgroup.centralizer (T : Set K)
  have : (Ct.subgroupOf Nt).Normal := centralizer_normal_normalizer T
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf ((⟨g, hg⟩ : Nt) : Nt ⧸ Ct.subgroupOf Nt) = 3 := by
    apply orderOf_eq_prime
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      simpa using h3
    · rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact h1
  have := orderOf_dvd_natCard ((⟨g, hg⟩ : Nt) : Nt ⧸ Ct.subgroupOf Nt)
  rw [hord, ← Subgroup.index_eq_card] at this
  exact this

end CFSG.Semidihedral.AllPrime

namespace CFSG.Semidihedral.AllPrime
open CFSG.QuasiDihedralFusion

public theorem qdd_exists_of_three_dvd_automizerIndex {K : Type*} [Group K] [Finite K]
    {T : Subgroup K} (h : 3 ∣ automizerIndex T) :
    ∃ g ∈ Subgroup.normalizer (T : Set K), g ^ 3 ∈ Subgroup.centralizer (T : Set K) ∧
      g ∉ Subgroup.centralizer (T : Set K) := by
  set Nt := Subgroup.normalizer (T : Set K)
  set Ct := Subgroup.centralizer (T : Set K)
  have : (Ct.subgroupOf Nt).Normal := centralizer_normal_normalizer T
  have h3 : 3 ∣ Nat.card (Nt ⧸ Ct.subgroupOf Nt) := by
    rw [← Subgroup.index_eq_card]
    exact h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' 3 h3
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, g.2, ?_, ?_⟩
  · have : ((g ^ 3 : Nt) : Nt ⧸ Ct.subgroupOf Nt) = 1 := by
      rw [QuotientGroup.mk_pow, ← hq, pow_orderOf_eq_one]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at this
    simpa using this
  · intro hg
    have : ((g : Nt) : Nt ⧸ Ct.subgroupOf Nt) = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [this, orderOf_one] at hq
    exact absurd hq (by norm_num)

end CFSG.Semidihedral.AllPrime

namespace CFSG.ABGTheoremB
open CFSG.QuasiDihedralFusion
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.ABGTheoremB.exists_of_three_dvd_automizerIndex_subgroupOf [Finite G] {T X : Subgroup G} (hTX : T ≤ X)
    (h : 3 ∣ automizerIndex (T.subgroupOf X)) :
    ∃ g ∈ X, g ∈ Subgroup.normalizer (T : Set G) ∧ g ^ 3 ∈ Subgroup.centralizer (T : Set G) ∧
      g ∉ Subgroup.centralizer (T : Set G) := by
  set T' : Subgroup X := T.subgroupOf X
  set Nt := Subgroup.normalizer (T' : Set X)
  set Ct := Subgroup.centralizer (T' : Set X)
  have hCN : Ct ≤ Nt := Subgroup.centralizer_le_normalizer _
  have : (Ct.subgroupOf Nt).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hCN).mpr
      (normalizer_le_centralizer_normalizer T')
  have h3 : 3 ∣ Nat.card (Nt ⧸ Ct.subgroupOf Nt) := by
    rw [← Subgroup.index_eq_card]
    exact h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' 3 h3
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨((g : X) : G), (g : X).2, (qdd_mem_normalizer_subgroupOf_iff hTX).mp g.2, ?_, ?_⟩
  · have hg3 : ((g ^ 3 : Nt) : Nt ⧸ Ct.subgroupOf Nt) = 1 := by
      rw [QuotientGroup.mk_pow, ← hq, pow_orderOf_eq_one]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hg3
    have := (Semidihedral.AllPrime.qdd_mem_centralizer_subgroupOf_iff hTX).mp hg3
    simpa using this
  · intro hg
    have hg' : ((g : Nt) : Nt ⧸ Ct.subgroupOf Nt) = 1 := by
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact (Semidihedral.AllPrime.qdd_mem_centralizer_subgroupOf_iff hTX).mpr hg
    rw [hg', orderOf_one] at hq
    exact absurd hq (by norm_num)

end CFSG.ABGTheoremB
