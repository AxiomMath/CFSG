module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.GCD
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.Quasithin.J4ZCent

open scoped commutatorElement

section Perfect

variable {G : Type*} [Group G]

theorem eq_bot_of_perfect_of_le_solvable {R H : Subgroup G} (hR : Group.IsSolvable R) (hHR : H ≤ R)
    (hH : ⁅H, H⁆ = H) : H = ⊥ := by
  have hperf := commutator_subgroupOf_self hHR hH
  have hbot : H.subgroupOf R = ⊥ := by
    by_contra hne
    exact (Group.IsSolvable.commutator_lt_of_ne_bot hne).ne hperf
  have := Subgroup.map_subgroupOf_eq_of_le hHR
  rw [hbot, Subgroup.map_bot] at this
  exact this.symm

theorem le_of_perfect_of_solvable [Finite G] {N K P : Subgroup G} (hK : Group.IsSolvable K)
    (hKN : ∀ k ∈ K, ∀ n ∈ N, k * n * k⁻¹ ∈ N) (hPNK : ∀ p ∈ P, ∃ n ∈ N, ∃ k ∈ K, p = n * k)
    (hP : ⁅P, P⁆ = P) : P ≤ N := by
  have hKnorm : K ≤ Subgroup.normalizer (N : Set G) := le_normalizer_of_conj_mem hKN
  have hNnorm : N ≤ Subgroup.normalizer (N : Set G) := Subgroup.le_normalizer
  have hPnorm : P ≤ Subgroup.normalizer (N : Set G) := by
    intro p hp
    obtain ⟨n, hn, k, hk, rfl⟩ := hPNK p hp
    exact Subgroup.mul_mem _ (hNnorm hn) (hKnorm hk)
  let A : Subgroup G := Subgroup.normalizer (N : Set G)
  let π : A →* A ⧸ N.subgroupOf A := QuotientGroup.mk' (N.subgroupOf A)
  let K' : Subgroup A := K.subgroupOf A
  let P' : Subgroup A := P.subgroupOf A
  have hK' : Group.IsSolvable K' :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe hKnorm).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hKnorm).injective
  let R : Subgroup (A ⧸ N.subgroupOf A) := (π.comp K'.subtype).range
  have hR : Group.IsSolvable R :=
    Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective (π.comp K'.subtype))
  have hPR : P'.map π ≤ R := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨n, hn, k, hk, hpk⟩ := hPNK q hq
    refine ⟨⟨⟨k, hKnorm hk⟩, hk⟩, ?_⟩
    show π ⟨k, hKnorm hk⟩ = π q
    have hq' : q = ⟨n, hNnorm hn⟩ * ⟨k, hKnorm hk⟩ := Subtype.ext hpk
    rw [hq', map_mul]
    have h1 : π ⟨n, hNnorm hn⟩ = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hn
    rw [h1, one_mul]
  have hperf : ⁅P'.map π, P'.map π⁆ = P'.map π := by
    rw [← Subgroup.map_commutator, commutator_subgroupOf_self hPnorm hP]
  have hbot := eq_bot_of_perfect_of_le_solvable hR hPR hperf
  intro p hp
  have hmem : π ⟨p, hPnorm hp⟩ ∈ P'.map π := ⟨⟨p, hPnorm hp⟩, hp, rfl⟩
  rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  exact hmem

theorem eq_of_perfect_lifts [Finite G] {K B B₀ : Subgroup G} (hK : Group.IsSolvable K)
    (hB : ⁅B, B⁆ = B) (hB₀ : ⁅B₀, B₀⁆ = B₀) (hKB₀ : ∀ k ∈ K, ∀ x ∈ B₀, k * x * k⁻¹ ∈ B₀)
    (hBB₀K : ∀ b ∈ B, ∃ x ∈ B₀, ∃ k ∈ K, b = x * k)
    (hB₀BK : ∀ x ∈ B₀, ∃ b ∈ B, ∃ k ∈ K, x = b * k)
    (hM : ∀ m ∈ B₀, m ∈ K → m ∈ Subgroup.normalizer (B : Set G)) : B = B₀ := by
  have h1 : B ≤ B₀ := le_of_perfect_of_solvable hK hKB₀ hBB₀K hB
  refine le_antisymm h1 ?_
  have hKs : Group.IsSolvable (B₀ ⊓ K : Subgroup G) :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion (inf_le_right : B₀ ⊓ K ≤ K))
      (Subgroup.inclusion_injective _)
  refine le_of_perfect_of_solvable hKs ?_ ?_ hB₀
  · intro k hk b hb
    exact (Subgroup.mem_normalizer_iff.mp (hM k hk.1 hk.2) b).mp hb
  · intro x hx
    obtain ⟨b, hb, k, hk, rfl⟩ := hB₀BK x hx
    have hkB₀ : k ∈ B₀ := by
      have := B₀.mul_mem (B₀.inv_mem (h1 hb)) hx
      simpa using this
    exact ⟨b, hb, k, ⟨hkB₀, hk⟩, rfl⟩

end Perfect

end CFSG.Quasithin.J4ZCent
