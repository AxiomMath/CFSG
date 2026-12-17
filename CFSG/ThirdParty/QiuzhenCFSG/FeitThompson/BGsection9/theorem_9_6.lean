module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection9.lemma_9_5
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

/-!
# Theorem 9.6 from BG Section 9

This file contains the support package and proof of Theorem 9.6 from `docs/section9.tex`.
-/

section Section9

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]

public theorem CFSG.section9_not_isCyclic_of_two_le_generatorRank
    {H : Type*} [Group H] [Finite H] (hHrank : 2 ≤ generatorRank H) :
    ¬ IsCyclic H := by
  intro hcyc
  have hle : generatorRank H ≤ 1 := generatorRank_le_one_of_isCyclic (G := H) hcyc
  omega

omit [IsMinCE G] in
public theorem CFSG.section9_prime_dvd_card_of_pSubgroup_two_le_generatorRank
    {p : ℕ} [Fact p.Prime] {B : Subgroup G}
    (hBp : IsPGroup p B) (hBgen : 2 ≤ generatorRank B) :
    p ∣ Nat.card G := by
  have hBnoncyc : ¬ IsCyclic B := section9_not_isCyclic_of_two_le_generatorRank hBgen
  have hBnontrivial : Nontrivial B := by
    by_contra hnt
    let : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    exact hBnoncyc (isCyclic_of_subsingleton (α := B))
  obtain ⟨n, hn_pos, hBcard⟩ :=
    (IsPGroup.nontrivial_iff_card (p := p) (G := B) (hG := hBp)).mp hBnontrivial
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  have hp_dvd_B : p ∣ Nat.card B := by
    rw [hBcard, pow_succ']
    exact dvd_mul_right p (p ^ m)
  exact hp_dvd_B.trans (Subgroup.card_subgroup_dvd_card B)

omit [IsMinCE G] in
private theorem CFSG.section9_subgroup_nontrivial_of_two_le_groupRank
    {K : Subgroup G} (hKrank : 2 ≤ groupRank K) :
    ∃ k : G, k ∈ K ∧ k ≠ 1 := by
  obtain ⟨_p, B, _hBp, _hBcomm, hBgen⟩ :=
    CFSG.section9_c92_exists_pSubgroup_two_le_generatorRank_of_two_le_groupRank (R := K) hKrank
  have hBnoncyc : ¬ IsCyclic B := section9_not_isCyclic_of_two_le_generatorRank hBgen
  have hBnontrivial : Nontrivial B := by
    by_contra hnt
    let : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    exact hBnoncyc (isCyclic_of_subsingleton (α := B))
  obtain ⟨b, hb_ne⟩ := exists_ne (1 : B)
  have hbK_ne : (b : K) ≠ 1 := by
    intro hb
    exact hb_ne (Subtype.ext hb)
  refine ⟨(b : K), (b : K).2, ?_⟩
  intro hbG
  exact hbK_ne (Subtype.ext hbG)

private theorem CFSG.section9_centralizer_ne_top_of_nontrivial_subgroup
    {K : Subgroup G} (hKnontrivial : ∃ k : G, k ∈ K ∧ k ≠ 1) :
    Subgroup.centralizer (K : Set G) ≠ ⊤ := by
  rcases hKnontrivial with ⟨k, hkK, hk_ne⟩
  intro htop
  have hk_center : k ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hxcent : x ∈ Subgroup.centralizer (K : Set G) := by
      rw [htop]
      exact Subgroup.mem_top x
    exact ((Subgroup.mem_centralizer_iff.mp hxcent) k hkK).symm
  have hk_one : k = 1 := by
    simpa [center_eq_bot_of_min_ce (G := G)] using hk_center
  exact hk_ne hk_one

omit [IsMinCE G] in
private theorem CFSG.section9_generatorRank_map_subtype_eq
    {K : Subgroup G} (A : Subgroup K) :
    generatorRank (A.map K.subtype) = generatorRank A := by
  rw [generatorRank_eq_group_rank, generatorRank_eq_group_rank]
  let e : A ≃* A.map K.subtype :=
    Subgroup.equivMapOfInjective (f := K.subtype) A K.subtype_injective
  exact (Group.rank_congr e).symm

private theorem CFSG.section9_unique_of_three_le_groupRank
    {K : Subgroup G} (hKproper : K ≠ ⊤) (hKrank : 3 ≤ groupRank K) :
    K ∈ section9UniqueSubgroups G := by
  classical
  obtain ⟨p0, B0, hB0p, hB0comm, hB0gen⟩ :=
    CFSG.section9_t91_exists_pSubgroup_three_le_generatorRank_of_three_le_groupRank (R := K) hKrank
  let p : ℕ := p0.val
  have hp : Nat.Prime p := p0.property
  let : Fact p.Prime := ⟨hp⟩
  let B : Subgroup G := B0.map K.subtype
  have hB_le_K : B ≤ K := Subgroup.map_subtype_le (H := K) B0
  have hBp : IsPGroup p B := by
    dsimp [B]
    exact IsPGroup.map hB0p K.subtype
  have hBcomm : IsMulCommutative B := by
    dsimp [B]
    let : IsMulCommutative B0 := hB0comm
    simpa using (Subgroup.map_isMulCommutative (f := K.subtype) (H := B0))
  have hBgen_eq : generatorRank B = generatorRank B0 := by
    simpa [B] using section9_generatorRank_map_subtype_eq (K := K) B0
  have hBgen : 3 ≤ generatorRank B := by
    simpa [hBgen_eq] using hB0gen
  have hBnoncyc : ¬ IsCyclic B :=
    section9_not_isCyclic_of_two_le_generatorRank (le_trans (by decide : 2 ≤ 3) hBgen)
  have hpG : p ∣ Nat.card G :=
    section9_prime_dvd_card_of_pSubgroup_two_le_generatorRank
      (G := G) hBp (le_trans (by decide : 2 ≤ 3) hBgen)
  have hpodd : p ≠ 2 := Odd.ne_two_of_dvd_nat IsMinCE.odd_order hpG
  obtain ⟨P, hBP⟩ := IsPGroup.exists_le_sylow (G := G) (p := p) hBp
  have hPrank : 3 ≤ groupRank (P : Subgroup G) :=
    groupRank_at_least_three_of_generatorRank_subgroup
      (q := p) hp hBP hBp hBcomm hBgen
  obtain ⟨A0, hA0scn⟩ :=
    lemma_5_1_a (p := p) hpodd (R := ↥(P : Subgroup G)) P.isPGroup hPrank
  let A : Subgroup G := A0.map (P : Subgroup G).subtype
  have hA_le_P : A ≤ (P : Subgroup G) :=
    Subgroup.map_subtype_le (H := (P : Subgroup G)) A0
  have hA_subgroupOf : A.subgroupOf (P : Subgroup G) = A0 := by
    simpa [A] using
      CFSG.map_subtype_subgroupOf_eq (H := (P : Subgroup G)) A0
  have hAscn : A ∈ scnPrimeSubgroups 3 p G := by
    refine ⟨P, hA_le_P, ?_⟩
    simpa [hA_subgroupOf] using hA0scn
  have hAunique : A ∈ section9UniqueSubgroups G := lemma_9_5 hAscn
  have hA0comm : IsMulCommutative A0 :=
    (scnSubgroup_normal_commutative
      (p := p) (R := ↥(P : Subgroup G)) P.isPGroup hA0scn).2
  have hAp : IsPGroup p A := by
    dsimp [A]
    exact IsPGroup.map (P.isPGroup.to_subgroup A0) (P : Subgroup G).subtype
  have hAcomm : IsMulCommutative A := by
    dsimp [A]
    let : IsMulCommutative A0 := hA0comm
    simpa using
      (Subgroup.map_isMulCommutative (f := (P : Subgroup G).subtype) (H := A0))
  have hA0gen : 3 ≤ generatorRank A0 :=
    scnSubgroup_generatorRank_at_least_three
      (p := p) hpodd (R := ↥(P : Subgroup G)) P.isPGroup hA0scn
  have hAgen_eq : generatorRank A = generatorRank A0 := by
    simpa [A] using
      section9_generatorRank_map_subtype_eq (K := (P : Subgroup G)) A0
  have hAgen : 3 ≤ generatorRank A := by
    simpa [hAgen_eq] using hA0gen
  have hB_le_centralizer : B ≤ Subgroup.centralizer (B : Set G) :=
    (Subgroup.le_centralizer_iff_isMulCommutative (K := B)).2 hBcomm
  have hcentralizerRank : 3 ≤ primeRank p (Subgroup.centralizer (B : Set G)) :=
    CFSG.section9_t91_primeRank_at_least_three_of_generatorRank_subgroup
      (q := p) hB_le_centralizer hBp hBcomm hBgen
  have hBunique : B ∈ section9UniqueSubgroups G :=
    corollary_9_3 (p := p) (A := A) (B := B)
      hAp hAcomm hBp hBnoncyc hAunique hAgen hcentralizerRank
  exact section9_unique_of_le hB_le_K hKproper hBunique

/-- Theorem 9.6, the Uniqueness Theorem. -/
public theorem CFSG.theorem_9_6
    {K : Subgroup G} (hKproper : K ≠ ⊤) (hKrank : 2 ≤ groupRank K)
    (hlarge : 3 ≤ groupRank K ∨
      3 ≤ groupRank (Subgroup.centralizer (K : Set G))) :
    K ∈ section9UniqueSubgroups G := by
  classical
  rcases hlarge with hKlarge | hcentralizerLarge
  · exact section9_unique_of_three_le_groupRank hKproper hKlarge
  · let C : Subgroup G := Subgroup.centralizer (K : Set G)
    have hKnontrivial : ∃ k : G, k ∈ K ∧ k ≠ 1 :=
      section9_subgroup_nontrivial_of_two_le_groupRank hKrank
    have hCproper : C ≠ ⊤ := by
      simpa [C] using
        section9_centralizer_ne_top_of_nontrivial_subgroup
          (K := K) hKnontrivial
    have hCunique : C ∈ section9UniqueSubgroups G :=
      section9_unique_of_three_le_groupRank
        (K := C) hCproper (by simpa [C] using hcentralizerLarge)
    have hK_le_centralizer_C : K ≤ Subgroup.centralizer (C : Set G) := by
      intro k hk
      rw [Subgroup.mem_centralizer_iff]
      intro c hc
      have hc' : c ∈ Subgroup.centralizer (K : Set G) := by
        simpa [C] using hc
      exact ((Subgroup.mem_centralizer_iff.mp hc') k hk).symm
    exact corollary_9_2 (L := C) (K := K) hCunique hK_le_centralizer_C hKrank

end Section9
