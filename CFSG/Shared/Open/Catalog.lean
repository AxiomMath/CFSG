module

public import CFSG.Open.Catalog
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.MatrixGroups.Suzuki
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Comparator.Defs
import CFSG.StronglyEmbedded.MatrixGroups.SzModel

namespace CFSG.Models

public theorem benderSzModel_eq_sz (n : ℕ) : CFSG.Theory.Comparator.SzModel n = CFSG.Open.Sz n := by
  simp only [CFSG.Theory.Comparator.SzModel, CFSG.Theory.Comparator.SzGenerators, CFSG.Open.Sz,
    CFSG.Open.SzGenerators]

end CFSG.Models

namespace CFSG.SignalizerFunctorTheorem.McBride.SzModel
open CFSG.Open
open CFSG.BenderSuzuki.MatrixGroups

public theorem sz_eq_suzukiMatrixGroup (n : ℕ) : Sz n = SuzukiMatrixGroup n :=
  (show CFSG.Theory.Comparator.SzModel n = Sz n by
      simp only [CFSG.Theory.Comparator.SzModel, CFSG.Theory.Comparator.SzGenerators, Sz,
        SzGenerators]).symm.trans (CFSG.BenderSuzuki.szModel_eq_suzukiMatrixGroup n)

end CFSG.SignalizerFunctorTheorem.McBride.SzModel
