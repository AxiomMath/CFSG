
module

public import CFSG.LocalAnalysis.SectionRank.SporadicCatalogBase

public import CFSG.LocalAnalysis.SectionRank.QuasisimpleCatalog
public import CFSG.LocalAnalysis.SectionRank.Sporadic.MathieuLocal
public import CFSG.LocalAnalysis.SectionRank.Sporadic.J4Local
public import CFSG.Sporadic.Mathieu.M12
public import CFSG.Sporadic.Mathieu.M24
public import CFSG.LocalAnalysis.SectionRank.Monster
public import CFSG.LocalAnalysis.SectionRank.Sporadic.Fi24prime
public import CFSG.LocalAnalysis.SectionRank.SporadicCover
import Certificates.Kernel.LocalQT.SR.Co1
import Certificates.Kernel.LocalQT.SR.Co2
import Certificates.Kernel.LocalQT.SR.Co3
import Certificates.Kernel.LocalQT.SR.Fi22
import Certificates.Kernel.LocalQT.SR.Fi23
import Certificates.Kernel.LocalQT.SR.HN
import Certificates.Kernel.LocalQT.SR.Ly
import Certificates.Kernel.LocalQT.SR.McL
import Certificates.Kernel.LocalQT.SR.ON
import Certificates.Kernel.LocalQT.SR.Suz
import Certificates.Kernel.LocalQT.SR.Th
public import CFSG.Certificates.Kernel.BabyMonster.E35B
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2Fast
public import Certificates.Data.CFSGNative.SectionRank.B
public meta import Certificates.Data.CFSGNative.SectionRank.B
public import Certificates.Data.CFSGNative.SectionRank.Co1
public meta import Certificates.Data.CFSGNative.SectionRank.Co1
public import Certificates.Data.CFSGNative.SectionRank.Co2
public meta import Certificates.Data.CFSGNative.SectionRank.Co2
public import Certificates.Data.CFSGNative.SectionRank.Co3
public meta import Certificates.Data.CFSGNative.SectionRank.Co3
public import Certificates.Data.CFSGNative.SectionRank.Fi22
public meta import Certificates.Data.CFSGNative.SectionRank.Fi22
public import Certificates.Data.CFSGNative.SectionRank.Fi23
public meta import Certificates.Data.CFSGNative.SectionRank.Fi23
public import Certificates.Data.CFSGNative.SectionRank.HN
public meta import Certificates.Data.CFSGNative.SectionRank.HN
public import Certificates.Data.CFSGNative.SectionRank.Ly
public meta import Certificates.Data.CFSGNative.SectionRank.Ly
public import Certificates.Data.CFSGNative.SectionRank.McL
public meta import Certificates.Data.CFSGNative.SectionRank.McL
public import Certificates.Data.CFSGNative.SectionRank.ON
public meta import Certificates.Data.CFSGNative.SectionRank.ON
public import Certificates.Data.CFSGNative.SectionRank.Suz
public meta import Certificates.Data.CFSGNative.SectionRank.Suz
public import Certificates.Data.CFSGNative.SectionRank.Th
public meta import Certificates.Data.CFSGNative.SectionRank.Th
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.SectionRank

open CFSG.Open CFSG.Blueprint
open scoped commutatorElement

variable {E : Type*} [Group E] [Finite E] [Group.IsPerfect E]

theorem M12_perfect_odd_cover_trivial
    (π : E →* NativeSporadic.M12) (hπ : Function.Surjective π)
    (hC : π.ker ≤ Subgroup.center E) (hodd : Odd (Nat.card π.ker)) : π.ker = ⊥ := by
  have hcard := CFSG.Sporadic.Mathieu.card_M12
  refine ker_eq_bot_of_sylow_kernel_eq_bot π hπ hC hodd fun r hr hr2 hsq _ Cp => ?_
  by_cases h3 : r = 3
  · subst h3
    obtain ⟨x, y, h, hx, hy, hz, hzx, hzy, hQ, hhx, hhy, hhz⟩ := M12_sylow3_cubic_witness
    exact OddCover.cubic_extraspecial_sylow_central_kernel π hπ hC hx hy hz hzx hzy hQ
      (by rw [hcard]; decide) hhx hhy hhz (by decide +revert) Cp
  · exfalso
    rw [hcard, show 95040 = (2 ^ 6 * 3 ^ 3) * [5, 11].prod by norm_num] at hsq
    exact not_sq_dvd_of_factorization hr (Nat.Coprime.mul_right
      (coprime_pow_of_ne hr Nat.prime_two hr2 _) (coprime_pow_of_ne hr Nat.prime_three h3 _))
      _ (by norm_num) (by decide) hsq

theorem M24_perfect_odd_cover_trivial
    (π : E →* NativeSporadic.M24) (hπ : Function.Surjective π)
    (hC : π.ker ≤ Subgroup.center E) (hodd : Odd (Nat.card π.ker)) : π.ker = ⊥ := by
  have hcard := CFSG.Sporadic.Mathieu.card_M24
  refine ker_eq_bot_of_sylow_kernel_eq_bot π hπ hC hodd fun r hr hr2 hsq _ Cp => ?_
  by_cases h3 : r = 3
  · subst h3
    obtain ⟨x, y, h, hx, hy, hz, hzx, hzy, hQ, hhx, hhy, hhz⟩ := M24_sylow3_cubic_witness
    exact OddCover.cubic_extraspecial_sylow_central_kernel π hπ hC hx hy hz hzx hzy hQ
      (by rw [hcard]; decide) hhx hhy hhz (by decide +revert) Cp
  · exfalso
    rw [hcard, show 244823040 = (2 ^ 10 * 3 ^ 3) * [5, 7, 11, 23].prod by norm_num] at hsq
    exact not_sq_dvd_of_factorization hr (Nat.Coprime.mul_right
      (coprime_pow_of_ne hr Nat.prime_two hr2 _) (coprime_pow_of_ne hr Nat.prime_three h3 _))
      _ (by norm_num) (by decide) hsq

theorem J4_perfect_odd_cover_trivial
    (hJ4 : J4OrderHyp) (π : E →* NativeSporadic.J4)
    (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E) (hodd : Odd (Nat.card π.ker)) :
    π.ker = ⊥ := by
  have : Finite NativeSporadic.J4 := Finite.of_surjective π hπ
  refine ker_eq_bot_of_sylow_kernel_eq_bot π hπ hC hodd fun r hr hr2 hsq _ Cp => ?_
  by_cases h3 : r = 3
  · subst h3
    obtain ⟨x, y, h, hx, hy, hz, hzx, hzy, hQ, hhx, hhy, hhz⟩ := J4_sylow3_cubic_witness
    exact OddCover.cubic_extraspecial_sylow_central_kernel π hπ hC hx hy hz hzx hzy hQ
      (fun h4 => absurd (h4.trans hJ4) (by decide)) hhx hhy hhz (by decide +revert) Cp
  by_cases h11 : r = 11
  · subst h11
    obtain ⟨x, y, h, hx, hy, hz, hzx, hzy, hQ, hhx, hhy, hhz⟩ := J4_sylow11_cubic_witness
    exact OddCover.cubic_extraspecial_sylow_central_kernel π hπ hC hx hy hz hzx hzy hQ
      (fun h4 => absurd (h4.trans hJ4) (by decide)) hhx hhy hhz (by decide +revert) Cp
  · exfalso
    have hsq' := hsq.trans hJ4
    rw [show 86775571046077562880 = (2 ^ 21 * 3 ^ 3 * 11 ^ 3) * [5, 7, 23, 29, 31, 37, 43].prod by
      norm_num] at hsq'
    exact not_sq_dvd_of_factorization hr (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (coprime_pow_of_ne hr Nat.prime_two hr2 _) (coprime_pow_of_ne hr Nat.prime_three h3 _))
      (coprime_pow_of_ne hr (by norm_num) h11 _)) _ (by norm_num) (by decide) hsq'

theorem catalog_sporadic_of
    (hJ4 : J4OrderHyp) : CatalogSporadicHyp := by
  intro L _ _ hL hSQT hodd hrep
  obtain ⟨s, ⟨e⟩⟩ := hrep
  have : Group.IsPerfect L := hL.1
  have hnt : Nontrivial (L ⧸ Subgroup.center L) := by
    have := hL.2.1
    infer_instance
  have htriv : ∀ {S : Type} [Group S] (e' : L ⧸ Subgroup.center L ≃* S),
      (∀ (π : L →* S), Function.Surjective π → π.ker ≤ Subgroup.center L →
        Odd (Nat.card π.ker) → π.ker = ⊥) → CatalogStepConclusion L :=
    fun e' h => (catalogStepConclusion_of_perfect_odd_cover_trivial hSQT hodd e' h).2
  have hex : ∀ {T : Type} [Group T], (∃ E : Subgroup T, IsElemAbelian 3 E ∧ Nat.card E = 3 ^ 4) →
      (L ⧸ Subgroup.center L ≃* T) → CatalogStepConclusion L := fun hT e' =>
    ((central_quotient_exclusion_of_three_rank_four hSQT _ le_rfl hT).false e').elim
  cases s with
  | M11 => exact (four_small_sporadic_odd_cover_step hL hodd (Or.inl rfl) e).1
  | M22 => exact (four_small_sporadic_odd_cover_step hL hodd (Or.inr (Or.inl rfl)) e).1
  | M23 => exact (four_small_sporadic_odd_cover_step hL hodd (Or.inr (Or.inr (Or.inl rfl))) e).1
  | J1 => exact (four_small_sporadic_odd_cover_step hL hodd (Or.inr (Or.inr (Or.inr rfl))) e).1
  | M12 => exact htriv (S := NativeSporadic.M12) e fun π hπ hC h => M12_perfect_odd_cover_trivial π hπ hC h
  | M24 => exact htriv (S := NativeSporadic.M24) e fun π hπ hC h => M24_perfect_odd_cover_trivial π hπ hC h
  | J2 => exact htriv (S := NativeSporadic.J2) e fun π hπ hC h => J2_perfect_odd_cover_trivial π hπ hC h
  | HS => exact htriv (S := NativeSporadic.HS) e fun π hπ hC h => HS_perfect_odd_cover_trivial π hπ hC h
  | He => exact htriv (S := NativeSporadic.He) e fun π hπ hC h => He_perfect_odd_cover_trivial π hπ hC h
  | Ru => exact htriv (S := NativeSporadic.Ru) e fun π hπ hC h => Ru_perfect_odd_cover_trivial π hπ hC h
  | J4 =>
    exact htriv (S := NativeSporadic.J4) e fun π hπ hC h => J4_perfect_odd_cover_trivial hJ4 π hπ hC h
  | J3 => exact ((J3_odd_central_quotient_exclusion hSQT _ le_rfl hodd).false e).elim
  | M => exact ((M_nontrivial_central_quotient_exclusion hSQT _ le_rfl hnt).false e).elim
  | McL => exact hex CertificateChecks.KernelLocalQT.mcl_elem e
  | Suz => exact hex CertificateChecks.KernelLocalQT.suz_elem e
  | ONan => exact hex CertificateChecks.KernelLocalQT.on_elem e
  | Co1 => exact hex CertificateChecks.KernelLocalQT.co1_elem e
  | Co2 => exact hex CertificateChecks.KernelLocalQT.co2_elem e
  | Co3 => exact hex CertificateChecks.KernelLocalQT.co3_elem e
  | Fi22 => exact hex CertificateChecks.KernelLocalQT.fi22_elem e
  | Fi23 => exact hex CertificateChecks.KernelLocalQT.fi23_elem e
  | Fi24Prime => exact hex Fi24prime_elementary_three_rank_four e
  | HN => exact hex CertificateChecks.KernelLocalQT.hn_elem e
  | Ly => exact hex CertificateChecks.KernelLocalQT.ly_elem e
  | Th => exact hex CertificateChecks.KernelLocalQT.th_elem e
  | B => exact hex CFSG.KC.BM.E35Group.elemAbelian_three_four_B e

end CFSG.SectionRank

end

namespace CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp
open CFSG.Blueprint

public theorem j1_perfect_odd_cover_trivial {E : Type} [Group E]
    [Finite E] [Group.IsPerfect E] (π : E →* NativeSporadic.J1)
    (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hodd : Odd (Nat.card π.ker)) : π.ker = ⊥ := by
  have : Finite NativeSporadic.J1 := Finite.of_surjective π hπ
  refine CFSG.SectionRank.ker_eq_bot_of_sylow_kernel_eq_bot π hπ hC hodd
    fun r hr hr2 hsq _ _ => ?_
  exfalso
  rw [CFSG.Sporadic.J1.card_J1] at hsq
  by_cases h3 : r = 3
  · subst h3
    exact absurd hsq (by norm_num)
  · exact (CFSG.SectionRank.small_sporadic_order_conditions (Or.inr (Or.inr (Or.inr rfl)))).2
      r hr hr2 h3 hsq

end CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp
