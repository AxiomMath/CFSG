module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosureSporFinal
public import Certificates.Certificate41505
public import Certificates.Certificate41506
public import Certificates.Certificate41507
import Certificates.Kernel.KDenseP.Norton41508

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure

open CFSG.SectionRank.Native

section Assembly


theorem wcSporadic_holds : WCSporadic :=
  wcSporadic_of_residues Certificates.certificate41505 Certificates.certificate41506 Certificates.certificate41507 CertificateChecks.KernelKDenseP.Norton41508.c41508

end Assembly

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure
