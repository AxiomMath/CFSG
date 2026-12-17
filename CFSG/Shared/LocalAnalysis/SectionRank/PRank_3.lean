module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.lemma_4_5_a

namespace CFSG.Quasithin.A1c
open CFSG.Open
variable {G : Type*} [Group G]

public theorem exists_isElemAbelian_card_sq [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : Subgroup G} (hB : IsPGroup p B) (hnc : ¬ IsCyclic B) :
    ∃ E : Subgroup G, E ≤ B ∧ IsElemAbelian p E ∧ Nat.card E = p ^ 2 := by
  have : Fact (IsPGroup p B) := ⟨hB⟩
  obtain ⟨S, -, hScard, hSel⟩ := CFSG.lemma_4_5_a hp2 hnc
  have hS : IsElemAbelian p S :=
    ⟨hSel.toIsMulCommutative, fun x hx => CFSG.elemPow_eq_one_of_isElementaryAbelian x hx⟩
  refine ⟨S.map B.subtype, Subgroup.map_subtype_le S, CFSG.SectionRank.isElemAbelian_map hS _, ?_⟩
  rw [Subgroup.card_map_of_injective B.subtype_injective, hScard]

end CFSG.Quasithin.A1c

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem isCyclic_sylow_three_of_pRank_le_one {N : Subgroup G}
    (hrank : CFSG.Open.pRank 3 N ≤ 1) (S₁ : Sylow 3 N) : IsCyclic (S₁ : Subgroup N) := by
  by_contra hnc
  have : Fact (IsPGroup 3 (S₁ : Subgroup N)) := ⟨S₁.isPGroup⟩
  obtain ⟨T, -, hTcard, hTel⟩ :=
    CFSG.lemma_4_5_a (R := (S₁ : Subgroup N)) (p := 3) (by norm_num) hnc
  let f : (S₁ : Subgroup N) →* G := N.subtype.comp (S₁ : Subgroup N).subtype
  have hf : Function.Injective f := N.subtype_injective.comp (S₁ : Subgroup N).subtype_injective
  have hEl : CFSG.IsElementaryAbelian 3 (T.map f) := hTel.map f
  have hEN : T.map f ≤ N := by
    rintro _ ⟨t, -, rfl⟩
    exact (t : N).2
  have hcard : Nat.card (T.map f) = 3 ^ 2 := by
    rw [Subgroup.card_map_of_injective hf, hTcard]
  have hElem : CFSG.Open.IsElemAbelian 3 (T.map f) :=
    ⟨hEl.toIsMulCommutative, fun x hx => CFSG.elemPow_eq_one_of_isElementaryAbelian x hx⟩
  have := CFSG.SectionRank.le_pRank (by norm_num : 1 < 3) hEN hElem hcard
  omega

end CFSG.LocalAnalysis.RankThreeUC
