module

public import CFSG.Sporadic.Recognition.M22Multiplier
public import Certificates.Certificate24093
import Certificates.Kernel.MatCC.M22.TabCheck
import Certificates.Kernel.Multipliers.M22Cov

public section

namespace CFSG.Sporadic.Recognition.M22Multiplier

open CFSG.CosetTable

theorem card_PG_m22Rels_le :
    Finite (PG 2 m22Rels) ∧ Nat.card (PG 2 m22Rels) ≤ 443520 :=
  Certificates.certificate24093.2

theorem center_cyclic_dvd_twelve_of_certificate
    {Q : Type} [Group Q]
    (hQ : Group.IsPerfect Q)
    (e : Q ⧸ Subgroup.center Q ≃* CFSG.Blueprint.NativeSporadic.M22) :
    IsCyclic (Subgroup.center Q) ∧ Nat.card (Subgroup.center Q) ∣ 12 :=
  center_cyclic_dvd_twelve CertificateChecks.KernelM22Tab.m22TabCheck_true card_PG_m22Rels_le CertificateChecks.KernelM22Cov.bounds hQ e

end CFSG.Sporadic.Recognition.M22Multiplier
