module

public import CFSG.Adapters.ProjectiveSpecialLinear
import Certificates.Kernel.PermCent.K22230F
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsCF23U52Action

public section

namespace CFSG.ComponentClassification.GSThmB.U52

open Subgroup

theorem card_centralizer_of_orderOf_eq_two
    {x : X₀} (hx : orderOf x = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set X₀)) = 82944 ∨
      Nat.card (Subgroup.centralizer ({x} : Set X₀)) = 4608 :=
  CertificateChecks.KernelPermCent.U52.card_centralizer_of_involution x hx

end CFSG.ComponentClassification.GSThmB.U52
