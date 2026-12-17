module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.LocalAnalysis.GLTheoremA.PComp
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.lemma_4_5_a

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
variable {G : Type} [Group G] [Finite G]

public theorem exists_elemAbelian_center_pQuot {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (J : Subgroup G) (hnc : ¬ IsCyclic (Subgroup.center (PQuot p J))) :
    ∃ U : Subgroup (PQuot p J), U ≤ Subgroup.center (PQuot p J) ∧ IsElemAbelian p U ∧
      Nat.card U = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (IsPGroup p (Subgroup.center (PQuot p J))) := ⟨l227_isPGroup_center_pQuot hp J⟩
  obtain ⟨E, -, hcard, hE⟩ := CFSG.lemma_4_5_a hp2 hnc
  have := hE
  have : CFSG.IsElementaryAbelian p (E.map (Subgroup.center (PQuot p J)).subtype) :=
    CFSG.IsElementaryAbelian.map_subtype
  refine ⟨E.map (Subgroup.center (PQuot p J)).subtype, Subgroup.map_subtype_le E,
    ⟨inferInstance, fun x hx => CFSG.elemPow_eq_one_of_isElementaryAbelian x hx⟩, ?_⟩
  rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hcard]

end CFSG.LocalAnalysis.GLTheoremA
