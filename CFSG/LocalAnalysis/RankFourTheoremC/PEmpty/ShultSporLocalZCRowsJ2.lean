module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.ShultSporLocalZC
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.ShultSporLocalZCJ2
import Certificates.Kernel.J2ZC.Glue

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal

open CFSG.Blueprint

noncomputable def closureJ2abEquivNative :
    ↥(Subgroup.closure ({j2a, j2b} : Set (GL (Fin 14) (ZMod 5)))) ≃* NativeSporadic.J2 :=
  (MulEquiv.subgroupCongr closure_j2ab).trans CFSG.Sporadic.Bridge.J2.nativeEquiv.symm

set_option maxHeartbeats 4000000 in
theorem row_J2_7 : KFactSporLocalRow .J2 7 := by
  obtain ⟨b⟩ := CFSG.Sporadic.Bridge.J2.nonempty_mulEquiv
  exact @row_of_zcw .J2 7 NativeSporadic.J2 inferInstance inferInstance ⟨b⟩
    (by rw [CFSG.Sporadic.J2.card_J2]; norm_num) CertificateChecks.J2ZCK.zcw_J2_kernel (by decide)

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal
