module

public import CFSG.RankThree.GF2n.Parrott.Section5LocalSigma
public import CFSG.RankThree.GF2n.Parrott.Section4Lemma42Steps
public import CFSG.RankThree.GF2n.Parrott.E27LineCount
public import CFSG.RankThree.GF2n.Parrott.Section1Fusion
public import CFSG.GroupTheory.PCore.Transport
public import CFSG.LocalAnalysis.UniquenessCase.UC6Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.RankThree.GF2n.Parrott

open CFSG CFSG.Open CFSG.ABGLocalTools CFSG.GroupTheory Subgroup
open CFSG.ComponentClassification.CatFactsSmall.PSp43

variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
theorem centerIn_J_le_inf_centralizer_of_isSylowOf (h : Tim79a.ParrottHyp z)
    (hZ : centerIn (J z) = centerIn (H z)) {M : Subgroup G} (hM : centerIn (J z) ≤ M)
    {T : Subgroup G} (hT : IsSylowOf 2 T (H z ⊓ M)) :
    centerIn (J z) ≤ T ⊓ centralizer (T : Set G) := by
  have hTH : T ≤ H z := hT.le.trans inf_le_left
  have hZC : centerIn (J z) ≤ H z ⊓ M := fun e he =>
    Subgroup.mem_inf.mpr ⟨J_le_H he.1, hM he⟩
  have hZT' : centerIn (J z) ≤ T := by
    refine le_isSylowOf_of_isPGroup_of_le_normalizer hT hZC ?_
      (IsPGroup.of_card (n := 2) (by rw [card_centerIn_J h]; norm_num))
    intro c hc
    refine centralizer_le_normalizer _ ?_
    rw [mem_centralizer_iff]
    intro e he
    have heH : e ∈ centerIn (H z) := hZ ▸ he
    exact (mem_centralizer_iff.mp heH.2 c hc.1).symm
  intro e he
  refine Subgroup.mem_inf.mpr ⟨hZT' he, ?_⟩
  rw [mem_centralizer_iff]
  intro t ht
  have heH : e ∈ centerIn (H z) := hZ ▸ he
  exact mem_centralizer_iff.mp heH.2 t (hTH ht)

omit [Finite G] in
theorem centerIn_J_le_centralizer_of_mem_H (hZ : centerIn (J z) = centerIn (H z)) {a : G}
    (haH : a ∈ H z) : centerIn (J z) ≤ centralizer ({a} : Set G) := fun e he => by
  rw [mem_centralizer_singleton_iff]
  have heH : e ∈ centerIn (H z) := hZ ▸ he
  exact (mem_centralizer_iff.mp heH.2 a haH).symm

theorem isSylowOf_centralizer_of_centre_card (h : Tim79a.ParrottHyp z)
    (hZ : centerIn (J z) = centerIn (H z))
    (A0 : ∀ g : G, (∃ e ∈ centerIn (J z), e ≠ 1 ∧ e ≠ z ∧ g ∈ centralizer ({e} : Set G)) →
      g * z * g⁻¹ ∈ H z → g * z * g⁻¹ = z)
    {y : G} (hyH : y ∈ H z) {T : Subgroup G}
    (hT : IsSylowOf 2 T (H z ⊓ centralizer ({y} : Set G)))
    (hZT : Nat.card ↥(T ⊓ centralizer (T : Set G)) = 4 ∨
      Nat.card ↥(T ⊓ centralizer (T : Set G)) = 8) :
    IsSylowOf 2 T (centralizer ({y} : Set G)) := by
  have hTH : T ≤ H z := hT.le.trans inf_le_left
  have hZW := centerIn_J_le_inf_centralizer_of_isSylowOf h hZ
    (centerIn_J_le_centralizer_of_mem_H hZ hyH) hT
  refine isSylowOf_of_normalizer_inf_le hT ?_
  intro n hn
  have hnW := normalizer_le_normalizer_inf_centralizer T (Subgroup.mem_inf.mp hn).1
  rcases hZT with h4 | h8
  · have hWeq : centerIn (J z) = T ⊓ centralizer (T : Set G) :=
      Subgroup.eq_of_le_of_card_ge hZW (by rw [h4, card_centerIn_J h])
    exact normalizer_centerIn_J_le h hZ (hWeq ▸ hnW)
  · exact normalizer_le_H_of_card_eight h hZ
      (fun g hg hgW => A0 g hg (hTH (Subgroup.mem_inf.mp hgW).1)) h8 hZW hnW

end CFSG.RankThree.GF2n.Parrott
