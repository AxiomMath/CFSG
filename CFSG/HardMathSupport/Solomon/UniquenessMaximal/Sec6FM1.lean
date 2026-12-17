module

public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6FDefs
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Lemma82
public import CFSG.LocalAnalysis.SectionRank.SQT
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7Defs
import CFSG.Shared.LocalAnalysis.GLTheoremB.BaseCase

public section

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB

variable {G : Type} [Group G] [Finite G]

private theorem iSup_le_glbCore {B : Subgroup G} (hS : GLStanding G 4 3) (hB : IsBOneMax 3 B)
    (Z : Subgroup G → Subgroup G) (hZ : ∀ E, Z E ≤ Subgroup.centralizer (E : Set G)) :
    (⨆ (E : Subgroup G) (_ : E ≤ B ∧ CFSG.pRank 3 ↥B - 1 ≤ CFSG.pRank 3 ↥E), Z E) ≤ GLBCore 3 3 B := by
  refine iSup₂_le fun E hE => ?_
  exact (hZ E).trans ((Subgroup.centralizer_le_normalizer _).trans
    (ia_normalizer_le_glbCore hE.1
      (((ia_three_le_pRank_sub_one hS hB).trans hE.2).trans (pRank_le_open_pRank hS.prime.one_lt E))))

theorem le_glbCore_of_gammaCl {B K : Subgroup G} (hS : GLStanding G 4 3) (hB : IsBOneMax 3 B)
    (hBN : B ≤ Subgroup.normalizer (K : Set G))
    (h : K ≤ gammaClBelow B K ⊔ GLAPPrimeCoreOf 3 K) : K ≤ GLBCore 3 3 B := by
  refine h.trans (sup_le ?_ (glaPPrimeCoreOf_le_glbCore hS hB hBN))
  refine iSup_le_glbCore hS hB
    (fun E => GLAPPrimeCoreOf 3 (K ⊓ Subgroup.centralizer (E : Set G)) ⊔
      GLAPLayer 3 (K ⊓ Subgroup.centralizer (E : Set G))) fun E => ?_
  exact sup_le ((glaPPrimeCoreOf_le _).trans inf_le_right) ((LocalAnalysis.GLTheoremA.glaPLayer_le_self_S4S _).trans inf_le_right)

theorem le_glbCore_of_gammaL {B K : Subgroup G} (hS : GLStanding G 4 3) (hB : IsBOneMax 3 B)
    (hBN : B ≤ Subgroup.normalizer (K : Set G))
    (h : K ≤ gammaLBelow B K ⊔ GLAPPrimeCoreOf 3 K) : K ≤ GLBCore 3 3 B := by
  refine h.trans (sup_le ?_ (glaPPrimeCoreOf_le_glbCore hS hB hBN))
  refine iSup_le_glbCore hS hB
    (fun E => GLAPLayer 3 (K ⊓ Subgroup.centralizer (E : Set G))) fun E => ?_
  exact (LocalAnalysis.GLTheoremA.glaPLayer_le_self_S4S _).trans inf_le_right

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
