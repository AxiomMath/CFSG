
module


public import CFSG.Sporadic.Schreier.J4SRankData
public meta import CFSG.Sporadic.Schreier.J4SRankData
import Certificates.Kernel.SporSch.J4S.RankP

public section

namespace CFSG.Sporadic.J4Schreier

theorem rows3_eta : rows3OK (etaP 1).1 = true ∧ rows3OK (etaP 14).1 = true :=
  CertificateChecks.KernelSporSch.J4Rank.facts.1

theorem q3Rows_eq : q3RowsOK Q3GenPairs = true :=
  CertificateChecks.KernelSporSch.J4Rank.facts.2

end CFSG.Sporadic.J4Schreier
