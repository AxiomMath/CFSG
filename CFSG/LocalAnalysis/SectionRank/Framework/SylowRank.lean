module

public import CFSG.LocalAnalysis.SectionRank.SQT
public import CFSG.LocalAnalysis.SectionRank.SubgroupRank

public section

namespace CFSG.SectionRank

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem pRank_sylow [hp : Fact p.Prime] (P : Sylow p G) :
    Open.pRank p (P : Subgroup G) = Open.pRank p (⊤ : Subgroup G) ∧
      CFSG.pRank p (P : Subgroup G) = CFSG.pRank p G := by
  have hp1 := hp.out.one_lt
  have h : Open.pRank p (P : Subgroup G) = Open.pRank p (⊤ : Subgroup G) := by
    refine le_antisymm (pRank_mono hp1 le_top) ?_
    obtain ⟨E, -, hE, hcard⟩ := exists_pRank hp1 (⊤ : Subgroup G)
    obtain ⟨Q, hEQ⟩ := (IsPGroup.of_card hcard).exists_le_sylow
    calc Open.pRank p (⊤ : Subgroup G) ≤ Open.pRank p (Q : Subgroup G) :=
          le_pRank hp1 hEQ hE hcard
      _ = Open.pRank p (⊤ : Subgroup (Q : Subgroup G)) := pRank_eq_pRank_top_subgroup _
      _ = Open.pRank p (⊤ : Subgroup (P : Subgroup G)) :=
          pRank_top_eq_of_mulEquiv hp1 (Q.equiv P)
      _ = Open.pRank p (P : Subgroup G) := (pRank_eq_pRank_top_subgroup _).symm
  refine ⟨h, ?_⟩
  rw [pRank_eq_open_pRank_top, pRank_eq_open_pRank_top, ← pRank_eq_pRank_top_subgroup, h]

end CFSG.SectionRank

end

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.Open
variable {G : Type} [Group G]

public theorem card_le_eight_of_pRank [Finite G] {X : Subgroup G} (hX : pRank 2 X = 3) :
    ∀ E : Subgroup G, E ≤ X → IsElemAbelian 2 E → Nat.card E ≤ 8 := by
  intro E hEX hE
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 E := fun x => ⟨1, by
    apply Subtype.ext
    simpa using hE.2 x x.2⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 hP
  have hX' : CFSG.Open.pRank 2 X = 3 := by
    rw [CFSG.SectionRank.pRank_eq_pRank_top_subgroup (p := 2) X,
      ← CFSG.SectionRank.pRank_eq_open_pRank_top 2 ↥X]
    exact hX
  have hk_le : k ≤ CFSG.Open.pRank 2 X :=
    CFSG.SectionRank.le_pRank (p := 2) (by norm_num) hEX hE hk
  rw [hX'] at hk_le
  calc Nat.card E = 2 ^ k := hk
    _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk_le
    _ = 8 := by norm_num

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
open Subgroup
variable {p : ℕ} [hp : Fact p.Prime]

public theorem pRank_top_eq_of_sylow_mulEquiv {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G']
    (P : Sylow p G) (P' : Sylow p G') (φ : P ≃* P') :
    CFSG.Open.pRank p (⊤ : Subgroup G) = CFSG.Open.pRank p (⊤ : Subgroup G') := by
  have h1 := (CFSG.SectionRank.pRank_sylow P).1
  have h2 := (CFSG.SectionRank.pRank_sylow P').1
  calc CFSG.Open.pRank p (⊤ : Subgroup G) = CFSG.Open.pRank p (P : Subgroup G) := h1.symm
    _ = CFSG.Open.pRank p (⊤ : Subgroup P) :=
        CFSG.SectionRank.pRank_eq_pRank_top_subgroup (P : Subgroup G)
    _ = CFSG.Open.pRank p (⊤ : Subgroup P') :=
        CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.out.one_lt φ
    _ = CFSG.Open.pRank p (P' : Subgroup G') :=
        (CFSG.SectionRank.pRank_eq_pRank_top_subgroup (P' : Subgroup G')).symm
    _ = CFSG.Open.pRank p (⊤ : Subgroup G') := h2

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.ComponentClassification.FooteLit
open CFSG
open Subgroup
variable {B : Type} [Group B] [Finite B]

public theorem _root_.CFSG.GH74.GLS.Th2.Obs.open_pRank_eq_pRank (H : Subgroup B) : Open.pRank 2 H = CFSG.pRank 2 ↥H := by
  rw [CFSG.SectionRank.pRank_eq_pRank_top_subgroup, ← CFSG.SectionRank.pRank_eq_open_pRank_top]

end CFSG.ComponentClassification.FooteLit
