module

public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.RankThree.GroupTheory.SteinbergBM

open Subgroup CFSG.RankThree.LocalRank
open scoped Pointwise

variable {G : Type*} [Group G]

theorem isSolvable_and_not_dvd_of_mul_two_group [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {R U M : Subgroup G} (hRM : R ≤ M) (hMR : M ≤ normalizer (R : Set G)) (hU : IsPGroup 2 U)
    (hUM : U ≤ M) (hM : ∀ x ∈ M, ∃ r ∈ R, ∃ u ∈ U, r * u = x) (hRs : Group.IsSolvable R)
    (hRp : ¬ p ∣ Nat.card R) : Group.IsSolvable M ∧ ¬ p ∣ Nat.card M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set R₀ := R.subgroupOf M with hR₀
  have : R₀.Normal := (normal_subgroupOf_iff_le_normalizer hRM).mpr hMR
  have hQ : IsPGroup 2 (M ⧸ R₀) := by
    intro q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective R₀ q
    obtain ⟨r, hr, u, hu, hru⟩ := hM m m.2
    obtain ⟨k, hk⟩ := hU ⟨u, hu⟩
    refine ⟨k, ?_⟩
    have hm : m = ⟨r, hRM hr⟩ * ⟨u, hUM hu⟩ := Subtype.ext hru.symm
    have hr1 : QuotientGroup.mk' R₀ (⟨r, hRM hr⟩ : M) = 1 := (QuotientGroup.eq_one_iff _).mpr hr
    have hu' : u ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
    have hu1 : (⟨u, hUM hu⟩ : M) ^ 2 ^ k = 1 := Subtype.ext (by simpa using hu')
    rw [hm, map_mul, hr1, one_mul, ← map_pow, hu1, map_one]
  have hR₀R : R₀ ≃* R := subgroupOfEquivOfLe hRM
  have hR₀s : Group.IsSolvable R₀ := Group.isSolvable_of_isSolvable_injective
    (f := hR₀R.toMonoidHom) hR₀R.injective
  refine ⟨?_, ?_⟩
  · have := hQ.isNilpotent
    refine Group.isSolvable_of_ker_le_range R₀.subtype (QuotientGroup.mk' R₀) fun x hx => ?_
    rw [QuotientGroup.ker_mk'] at hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ
    have hcard := card_eq_card_quotient_mul_card_subgroup R₀
    rw [hk, Nat.card_congr hR₀R.toEquiv] at hcard
    rw [hcard]
    intro hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact hRp h

theorem frattini_normalizer_two_core_solvable_prime_complement_containment [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {D R : Subgroup G} (hRH : R ≤ centralizer (D : Set G))
    (hRn : (R.subgroupOf (centralizer (D : Set G))).Normal) (hRs : Group.IsSolvable R)
    (hRp : ¬ p ∣ Nat.card R) (S : Sylow 2 R) :
    CFSG.inSubgroup (CFSG.pCore 2)
        (normalizer (((S : Subgroup R).map R.subtype : Subgroup G) : Set G)) ⊓
        centralizer (D : Set G) ≤
      CFSG.inSubgroup (aschbacherSolvableCore p) (centralizer (D : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set H := centralizer (D : Set G) with hHdef
  set N := normalizer (((S : Subgroup R).map R.subtype : Subgroup G) : Set G) with hNdef
  set P := CFSG.inSubgroup (CFSG.pCore 2) N with hPdef
  set U := P ⊓ H with hUdef
  have hHR : H ≤ normalizer (R : Set G) := (normal_subgroupOf_iff_le_normalizer hRH).mp hRn
  have hNP : N ≤ normalizer (P : Set G) := LocalAnalysis.GorensteinLyons.le_normalizer_inSubgroup_pCore 2 N
  have hP2 : IsPGroup 2 P := (CFSG.pCore_isPGroup (p := 2) (G := N)).map N.subtype
  have hUR : U ≤ normalizer (R : Set G) := inf_le_right.trans hHR
  set M := R ⊔ U with hMdef
  have hMcoe : (M : Set G) = (R : Set G) * (U : Set G) :=
    coe_mul_of_right_le_normalizer_left R U hUR
  have hMdec : ∀ x ∈ M, ∃ r ∈ R, ∃ u ∈ U, r * u = x := fun x hx => by
    have hx' : x ∈ (M : Set G) := hx
    rw [hMcoe] at hx'
    obtain ⟨r, hr, u, hu, rfl⟩ := hx'
    exact ⟨r, hr, u, hu, rfl⟩
  have hMH : M ≤ H := sup_le hRH inf_le_right
  have hKM : H ⊓ N ≤ normalizer (M : Set G) := by
    refine HardMathSupport.Timmesfeld.Balance.Alt.le_normalizer_of_forward fun k hk x hx => ?_
    obtain ⟨r, hr, u, hu, rfl⟩ := hMdec x hx
    have hkr : k * r * k⁻¹ ∈ R := (mem_normalizer_iff.mp (hHR hk.1) r).mp hr
    have hku : k * u * k⁻¹ ∈ U :=
      ⟨(mem_normalizer_iff.mp (hNP hk.2) u).mp hu.1, H.mul_mem (H.mul_mem hk.1 hu.2)
        (H.inv_mem hk.1)⟩
    have he : k * (r * u) * k⁻¹ = (k * r * k⁻¹) * (k * u * k⁻¹) := by group
    rw [he]
    exact mul_mem (Subgroup.mem_sup_left hkr) (Subgroup.mem_sup_right hku)
  have hHM : H ≤ normalizer (M : Set G) := by
    intro h hh
    obtain ⟨r, hr, hrh⟩ := exists_mul_mem_normalizer_of_sylow S (hHR hh)
    have hk : r * h ∈ normalizer (M : Set G) :=
      hKM ⟨H.mul_mem (hRH hr) hh, hrh⟩
    have hr' : r⁻¹ ∈ normalizer (M : Set G) := le_normalizer (M.inv_mem (Subgroup.mem_sup_left hr))
    simpa using mul_mem hr' hk
  have hMn : (M.subgroupOf H).Normal := (normal_subgroupOf_iff_le_normalizer hMH).mpr hHM
  obtain ⟨hMs, hMp⟩ := isSolvable_and_not_dvd_of_mul_two_group hp hp2 le_sup_left
    (sup_le le_normalizer hUR) (hP2.to_le inf_le_left) le_sup_right hMdec hRs hRp
  have hMHe : M.subgroupOf H ≃* M := subgroupOfEquivOfLe hMH
  have hle := (solvable_prime_complement_core_characterization (H := H) hp).2.2.2.1
    (M.subgroupOf H) hMn
    (Group.isSolvable_of_isSolvable_injective (f := hMHe.toMonoidHom) hMHe.injective)
    (by rwa [Nat.card_congr hMHe.toEquiv])
  intro x hx
  have hxM : x ∈ M := Subgroup.mem_sup_right hx
  exact ⟨⟨x, hMH hxM⟩, hle (show (⟨x, hMH hxM⟩ : H) ∈ M.subgroupOf H from hxM), rfl⟩

end CFSG.RankThree.GroupTheory.SteinbergBM
