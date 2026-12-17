module

public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
public import CFSG.Quasithin.Background.B6Sections
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup

variable {G : Type} [Group G] [Finite G]

noncomputable def uc22p22rPhi {K H : Subgroup G} (hKH : K ≤ H) : ↥(K.subgroupOf H) →* Bar2 K :=
  (QuotientGroup.mk' (CFSG.pCore 2 ↥K)).comp (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom

omit [Finite G] in
theorem uc22p22rPhi_surjective {K H : Subgroup G} (hKH : K ≤ H) :
    Function.Surjective (uc22p22rPhi hKH) :=
  (QuotientGroup.mk'_surjective _).comp (Subgroup.subgroupOfEquivOfLe hKH).surjective

omit [Finite G] in
theorem uc22p22rPhi_ker {K H : Subgroup G} (hKH : K ≤ H) (n : ↥(K.subgroupOf H))
    (hn : n ∈ (uc22p22rPhi hKH).ker) : (((n : ↥H) : H) : G) ∈ pCoreOf 2 K := by
  have h : (Subgroup.subgroupOfEquivOfLe hKH n) ∈ CFSG.pCore 2 ↥K := by
    have h1 : (uc22p22rPhi hKH) n = 1 := hn
    exact (QuotientGroup.eq_one_iff _).1 h1
  exact ⟨_, h, rfl⟩

omit [Finite G] in
theorem uc22p22r_quasisimple_quot {K H : Subgroup G} (hKH : K ≤ H)
    (hKq : CFSG.Open.IsQuasisimple (Bar2 K)) :
    CFSG.Open.IsQuasisimple (↥(K.subgroupOf H) ⧸ (uc22p22rPhi hKH).ker) :=
  CFSG.Open.IsQuasisimple.of_mulEquiv
    (QuotientGroup.quotientKerEquivOfSurjective _ (uc22p22rPhi_surjective hKH)) hKq

end CFSG.LocalAnalysis.UniquenessCase.UC22
