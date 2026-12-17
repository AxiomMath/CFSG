module

public import CFSG.LocalAnalysis.RankThreeTheoremC.K1NoBMDefs
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactSections3

namespace CFSG.LocalAnalysis.RankThreeTheoremC

public theorem notBM_of_notSecExcl3 {K : Type} [Group K] (h : NotSecExcl3 K) : NotBM K :=
  ⟨h .B (by simp [sectionExcludedNames3]), h .M (by simp [sectionExcludedNames3])⟩

end CFSG.LocalAnalysis.RankThreeTheoremC
