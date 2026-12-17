module

public import CFSG.LocalAnalysis.GLTheoremB.PCompBasics
public import CFSG.LargeExtraspecial.S5Comp

public section

namespace CFSG.LocalAnalysis.GLTheoremA.H1420

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem not_le_glaPPrimeCoreOf_of_component {p : ℕ} (hp : p.Prime) {X I J : Subgroup G}
    (hI : GLAPComponent p X I) (hXJ : X ≤ J) : ¬ I ≤ GLAPPrimeCoreOf p J := by
  intro hIO
  have hIX : I ≤ X := hI.1
  have hIOX : I ≤ GLAPPrimeCoreOf p X := fun i hi =>
    idiag_core_inf_le hp hXJ ⟨hIO hi, hIX hi⟩
  apply ne_bot_of_isComponentOf_top hI.2.2.1
  rw [eq_bot_iff]
  rintro _ ⟨⟨i, hi⟩, hi', rfl⟩
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨z, hz, hzi⟩ := hIOX (Subgroup.mem_subgroupOf.1 hi')
  have hzeq : z = ⟨i, hi⟩ := Subtype.ext hzi
  rw [← hzeq]
  exact hz

theorem normalizer_of_centralized {p : ℕ} (hp : p.Prime) {H J I : Subgroup G} {y : G}
    (hJ : GLAPComponent p H J) (hyH : y ∈ Subgroup.normalizer (H : Set G))
    (hIJ : I ≤ J) (hIy : I ≤ Subgroup.centralizer ({y} : Set G))
    (hIperf : ⁅I, I⁆ = I) (hIn : ¬ I ≤ GLAPPrimeCoreOf p J) :
    y ∈ Subgroup.normalizer (J : Set G) := by
  classical
  by_contra hnot
  have hHy : GLBConj y H = H := mem_normalizer_iff_gLBConj_eq.1 hyH
  have hJ' : GLAPComponent p H (GLBConj y J) := by
    have h := glaPComponent_gLBConj hJ y
    rwa [hHy] at h
  have hne : GLBConj y J ≠ J := fun h => hnot (mem_normalizer_iff_gLBConj_eq.2 h)
  have hbar : barX p H J ≠ barX p H (GLBConj y J) := fun h =>
    hne (glaPComponent_unique hJ hJ' h).symm
  have hcomm : ⁅barX p H J, barX p H (GLBConj y J)⁆ = ⊥ :=
    UniquenessCase.PartTwo.s15_semiBot_commute_of_isComponentOf_ne hJ.2.2.1 hJ'.2.2.1 hbar
  have hJH : J ≤ H := hJ.1
  have hO : ∀ j ∈ J, ∀ i ∈ I, ⁅j, i⁆ ∈ GLAPPrimeCoreOf p H := by
    intro j hj i hi
    have hiJ : i ∈ J := hIJ hi
    have hiH : i ∈ H := hJH hiJ
    have hjH : j ∈ H := hJH hj
    have hiJ' : i ∈ GLBConj y J := by
      rw [mem_gLBConj]
      have hc : y * i = i * y := Subgroup.mem_centralizer_iff.1 (hIy hi) y (Set.mem_singleton y)
      have : y * i * y⁻¹ = i := by
        rw [hc]
        group
      rw [this]
      exact hiJ
    have h1 : QuotientGroup.mk' (GLAPPrimeCore p ↥H) ⟨j, hjH⟩ ∈ barX p H J :=
      Subgroup.mem_map.2 ⟨⟨j, hjH⟩, Subgroup.mem_subgroupOf.2 hj, rfl⟩
    have h2 : QuotientGroup.mk' (GLAPPrimeCore p ↥H) ⟨i, hiH⟩ ∈ barX p H (GLBConj y J) :=
      Subgroup.mem_map.2 ⟨⟨i, hiH⟩, Subgroup.mem_subgroupOf.2 hiJ', rfl⟩
    have h3 : ⁅QuotientGroup.mk' (GLAPPrimeCore p ↥H) ⟨j, hjH⟩,
        QuotientGroup.mk' (GLAPPrimeCore p ↥H) ⟨i, hiH⟩⁆ ∈ (⊥ : Subgroup (↥H ⧸ GLAPPrimeCore p ↥H)) := by
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator h1 h2
    rw [Subgroup.mem_bot, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at h3
    refine ⟨⁅(⟨j, hjH⟩ : ↥H), ⟨i, hiH⟩⁆, h3, ?_⟩
    simp [commutatorElement_def]
  have hIO : ⁅I, I⁆ ≤ GLAPPrimeCoreOf p J := by
    refine Subgroup.commutator_le.2 fun i hi i' hi' => ?_
    have hmemO : ⁅i, i'⁆ ∈ GLAPPrimeCoreOf p H := hO i (hIJ hi) i' hi'
    have hmemJ : ⁅i, i'⁆ ∈ J :=
      (Subgroup.commutator_le_of_le le_rfl le_rfl) (Subgroup.commutator_mem_commutator (hIJ hi) (hIJ hi'))
    exact idiag_core_inf_le hp hJH ⟨hmemO, hmemJ⟩
  exact hIn (hIperf ▸ hIO)

end CFSG.LocalAnalysis.GLTheoremA.H1420

end
