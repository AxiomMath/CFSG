module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDiscPf63E64Slot
import Certificates.Kernel.E64Aut.Glue
public import Certificates.Certificate393003
public import Certificates.Data.E64Aut

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame

namespace TwinDisc

namespace E64

theorem e64AutModel_of_cert : E64AutModel :=
  ⟨KD.E64Aut.e64Center_k, fun θ _ hα h hT hF => KD.E64Aut.e64Aut_k θ hα h hT hF⟩

end E64


theorem discUZetaTriAt_e64 {n : ℕ} :
    DiscUZetaTriAt n shapeE64 :=
  E64.discUZetaTriAt_e64_of_model E64.e64AutModel_of_cert

end TwinDisc

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
