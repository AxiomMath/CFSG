module

public import CFSG.ClassicalInvolution.Asc77.AscT3CIIStmt
public import CFSG.ClassicalInvolution.Asc77.AscT3Final
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.ClassicalInvolution.Asc77.T3CII

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Asc77.T3
  CFSG.ClassicalInvolution.Disconnected
open scoped commutatorElement

variable {G : Type} [Group G]

theorem conjSub_mem_twinSet {Ω : Set (Subgroup G)} (hΩ : ConjInvariant Ω) {K L : Subgroup G}
    {z : G} (hz : IsUniqueInvolution K z) (hL : L ∈ twinSet Ω K) {c : G}
    (hc : c ∈ Subgroup.centralizer ({z} : Set G)) : conjSub c L ∈ twinSet Ω K := by
  obtain ⟨hLΩ, z', hz'K, hz'L⟩ := hL
  have e : z' = z := hz'K.eq hz
  subst e
  refine ⟨hΩ c L hLΩ, z', hz'K, ?_⟩
  have := hz'L.conj c
  rwa [mul_conj_eq_of_mem_centralizer hc] at this

theorem conjSub_mem_pair {Ω : Set (Subgroup G)} (hΩ : ConjInvariant Ω) {K K' L : Subgroup G}
    {z : G} (hz : IsUniqueInvolution K z) (htw : twinSet Ω K = {K, K'}) (hL : L = K ∨ L = K')
    {c : G} (hc : c ∈ Subgroup.centralizer ({z} : Set G)) :
    conjSub c L = K ∨ conjSub c L = K' := by
  have hmem : L ∈ twinSet Ω K := by rw [htw]; exact hL
  have := conjSub_mem_twinSet hΩ hz hmem hc
  rwa [htw] at this

theorem conjSub_sup_pair {Ω : Set (Subgroup G)} (hΩ : ConjInvariant Ω) {K K' : Subgroup G}
    {z : G} (hz : IsUniqueInvolution K z) (htw : twinSet Ω K = {K, K'}) (hne : K' ≠ K) {c : G}
    (hc : c ∈ Subgroup.centralizer ({z} : Set G)) : conjSub c (K ⊔ K') = K ⊔ K' := by
  have h1 := conjSub_mem_pair hΩ hz htw (Or.inl rfl) hc
  have h2 := conjSub_mem_pair hΩ hz htw (Or.inr rfl) hc
  have hinj : conjSub c K ≠ conjSub c K' := fun h => hne ((conjSub_inj c).mp h).symm
  rw [AschTight.Sec7.conjSub_sup_eq]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hinj
  · rw [h1, h2]
  · rw [h1, h2, sup_comm]
  · exact absurd (h1.trans h2.symm) hinj

section Normalizer

variable [Finite G]

omit [Finite G] in
theorem conjSub_sec20X_le {Ω : Set (Subgroup G)} (hΩ : ConjInvariant Ω) {K K' : Subgroup G}
    {z : G} (hz : IsUniqueInvolution K z) (htw : twinSet Ω K = {K, K'}) {c : G}
    (hc : c ∈ Subgroup.centralizer ({z} : Set G)) :
    conjSub c (sec20X Ω z K K') ≤ sec20X Ω z K K' := by
  unfold sec20X
  rw [AschTight.Sec7.conjSub_sup_eq, AschTight.Sec7.conjSub_sup_eq]
  have h1 := conjSub_mem_pair hΩ hz htw (Or.inl rfl) hc
  have h2 := conjSub_mem_pair hΩ hz htw (Or.inr rfl) hc
  refine sup_le (sup_le ?_ ?_) ?_
  · refine le_trans (AschTight.Sec7.conjSub_iSup_le ?_) (le_trans le_sup_left le_sup_left)
    intro U hU
    refine ⟨USet.conj hΩ hU.1 c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (Subgroup.centralizer _).mul_mem ((Subgroup.centralizer _).mul_mem hc (hU.2 hy))
      ((Subgroup.centralizer _).inv_mem hc)
  · rcases h1 with h | h <;> rw [h]
    · exact le_trans le_sup_right le_sup_left
    · exact le_sup_right
  · rcases h2 with h | h <;> rw [h]
    · exact le_trans le_sup_right le_sup_left
    · exact le_sup_right

theorem le_normalizer_sec20X {Ω : Set (Subgroup G)} (hΩ : ConjInvariant Ω) {K K' : Subgroup G}
    {z : G} (hz : IsUniqueInvolution K z) (htw : twinSet Ω K = {K, K'}) :
    Subgroup.centralizer ({z} : Set G) ≤ Subgroup.normalizer (sec20X Ω z K K' : Set G) :=
  fun _ hc => Thompson.mem_normalizer_of_conjSub_le (conjSub_sec20X_le hΩ hz htw hc)

omit [Finite G] in
theorem le_normalizer_sup_pair {Ω : Set (Subgroup G)} (hΩ : ConjInvariant Ω) {K K' : Subgroup G}
    {z : G} (hz : IsUniqueInvolution K z) (htw : twinSet Ω K = {K, K'}) (hne : K' ≠ K) :
    Subgroup.centralizer ({z} : Set G) ≤ Subgroup.normalizer ((K ⊔ K' : Subgroup G) : Set G) :=
  fun _ hc => mem_normalizer_iff_conjSub_eq.mpr (conjSub_sup_pair hΩ hz htw hne hc)

end Normalizer

section TwinData

variable {Ω : Set (Subgroup G)}

structure Twin20 (Ω : Set (Subgroup G)) (K K' : Subgroup G) (z : G) (S V : Subgroup G) :
    Prop where
  hΩ : ConjInvariant Ω
  hz : IsUniqueInvolution K z
  htw : twinSet Ω K = {K, K'}
  hne : K' ≠ K
  hSz : S ≤ Subgroup.centralizer ({z} : Set G)
  hV : V ∈ USet Ω
  hVS : V ≤ S
  hV2 : IsPGroup 2 V

end TwinData

end CFSG.ClassicalInvolution.Asc77.T3CII
