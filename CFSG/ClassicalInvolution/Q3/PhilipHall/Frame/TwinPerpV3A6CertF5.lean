module

public import Certificates.Certificate517508
public import Certificates.Data.AE6CertF5

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.A6S

open Certificates.AE6Model

theorem fLetterHat_spec : ∀ x : Fin 7, (fLetterHat.getD x.val []).length = 12 ∧
    ∀ i : Fin 12, (fLetterHat.getD x.val []).getD i.val 0 = (ae6LetterHat x i).val := by
  decide

theorem fGammaHat_spec : ∀ c : Fin 2, (fGammaHat.getD c.val []).length = 12 ∧
    ∀ i : Fin 12, (fGammaHat.getD c.val []).getD i.val 0 = (ae6GammaHat c i).val := by
  decide


end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.A6S
