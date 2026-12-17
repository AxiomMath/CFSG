module

public import CFSG.Sporadic.Recognition.M23Multiplier
public import Certificates.Certificate24000
import Certificates.Kernel.M23Mult.Bounds

public section

namespace CFSG.Sporadic.Recognition.M23Multiplier

open CFSG.CosetTable CFSG.LieType.Multipliers CFSG.Open CFSG.Sporadic.Recognition.CoverRecipe

theorem isPresentation_m23Gen_of_certificate :
    IsPresentation m23Gen (wordSet m23Rels) := by
  obtain ⟨hfin, hcard⟩ := CertificateChecks.KernelM23Mult.card_presented
  have : Finite (PresentedGroup (wordSet m23Rels)) := hfin
  exact IsPresentation.of_card_le (lift_m23Gen_rels CertificateChecks.KernelM23Mult.tab)
    (closure_m23Gen CertificateChecks.KernelM23Mult.tab) (hcard.trans CFSG.Sporadic.Schreier.m23_card.ge)

theorem card_griessHopfMultiplier_M23_of_certificate :
    Nat.card (griessHopfMultiplier CFSG.Blueprint.NativeSporadic.M23) = 1 := by
  obtain ⟨hfin, hcard⟩ := CertificateChecks.KernelM23Mult.card_cover
  obtain ⟨hpos, hle⟩ := card_griessHopfMultiplier_le_of_cover (cw := m23CommWord) (p := 1)
    isPresentation_m23Gen_of_certificate (fun i => m23CommW_mem_commutator i)
    (fun i => lift_m23CommW CertificateChecks.KernelM23Mult.tab i)
    ⟨hfin, hcard.trans (by rw [one_mul, CFSG.Sporadic.Schreier.m23_card])⟩
  omega

theorem card_ker_eq_one_of_certificate
    {E : Type} [Group E] [Group.IsPerfect E]
    (q : E →* CFSG.Blueprint.NativeSporadic.M23) (hq : Function.Surjective q)
    (hker : q.ker ≤ Subgroup.center E) : Nat.card q.ker = 1 :=
  Nat.dvd_one.1 (card_ker_dvd_of_cover (p := 1) (cw := m23CommWord)
    isPresentation_m23Gen_of_certificate (fun i => m23CommW_mem_commutator i)
    (fun i => lift_m23CommW CertificateChecks.KernelM23Mult.tab i)
    card_griessHopfMultiplier_M23_of_certificate q hq hker)

theorem card_center_eq_one_of_certificate
    {Q : Type} [Group Q] (hQ : Group.IsPerfect Q)
    (e : Q ⧸ Subgroup.center Q ≃* CFSG.Blueprint.NativeSporadic.M23) :
    Nat.card (Subgroup.center Q) = 1 :=
  Nat.dvd_one.1 (card_center_dvd_of_cover (p := 1) (cw := m23CommWord)
    isPresentation_m23Gen_of_certificate (fun i => m23CommW_mem_commutator i)
    (fun i => lift_m23CommW CertificateChecks.KernelM23Mult.tab i)
    card_griessHopfMultiplier_M23_of_certificate hQ e)

end CFSG.Sporadic.Recognition.M23Multiplier
