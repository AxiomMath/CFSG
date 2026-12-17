module

public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
import all CFSG.Blueprint.NativeSporadic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import Certificates.Kernel.LocalComp.ThOrderSound
public import CFSG.LocalAnalysis.EvenSmallLie.CatalogOrdersThData
public meta import CFSG.LocalAnalysis.EvenSmallLie.CatalogOrdersThData
public import Certificates.Data.CFSGNative.SectionRank.Th
public meta import Certificates.Data.CFSGNative.SectionRank.Th

public section

namespace CFSG.EvenSmallLie.CatalogOrders

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native
open scoped Matrix

theorem dvd_card_of_prodOrderOK {M V : Type} {O : Ops M V} {p d : ℕ} (Sp : OpsSpec O p d)
    {sA sB : String} {q k : ℕ} (hq : q.Prime) (h : prodOrderOK O sA sB q k = true) :
    q ∣ Nat.card (NativeSporadic.seedMonoid p d 1 sA sB)ˣ := by
  simp only [prodOrderOK, Bool.and_eq_true] at h
  obtain ⟨hpow, hmove⟩ := h
  have hA := Sp.decode_wf sA
  have hB := Sp.decode_wf sB
  have hX := Sp.mul_wf hA hB
  have hXm : Sp.toMat (O.mul (O.decode sA) (O.decode sB)) =
      NativeSporadic.decode p d 1 sA * NativeSporadic.decode p d 1 sB := by
    rw [Sp.toMat_mul hA hB, Sp.toMat_decode, Sp.toMat_decode]
  obtain ⟨hP, hPm⟩ := Sp.pow_spec hX q
  have h1 := Sp.toMat_eq hP Sp.one_wf hpow
  rw [hPm, Sp.toMat_one, hXm] at h1
  have hmem : NativeSporadic.decode p d 1 sA * NativeSporadic.decode p d 1 sB ∈
      NativeSporadic.seedMonoid p d 1 sA sB :=
    Submonoid.mul_mem _ (Submonoid.subset_closure (Set.mem_insert _ _))
      (Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl))
  refine dvd_card_units _ hmem hq h1 fun hone => ?_
  apply Sp.toVec_ne hmove
  rw [Sp.toVec_vmul (Sp.unit_wf k) hX, hXm, hone, Matrix.vecMul_one]

theorem nineteen_dvd_card_Th
    : 19 ∣ Nat.card CFSG.Blueprint.NativeSporadic.Th :=
  dvd_card_of_prodOrderOK (spec2 248) (by norm_num) CertificateChecks.KernelLC.cert3005

end CFSG.EvenSmallLie.CatalogOrders
