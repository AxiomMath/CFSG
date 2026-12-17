module

public import CFSG.LocalAnalysis.EvenSmallLie.SympSix.Co3IdentDefs
public meta import CFSG.LocalAnalysis.EvenSmallLie.SympSix.Co3IdentDefs
public meta import CFSG.Certificates.CosetTablePresented
public import CFSG.LocalAnalysis.EvenSmallLie.SympSix.Co3IdentCardInputs
public import Certificates.Certificate3090
public import CFSG.Certificates.CosetTableColumns
public import CFSG.Certificates.CosetTableShort
import Certificates.Kernel.Misc.Coset.C3090

public section

namespace CFSG.EvenSmallLie.SympSix.Co3Ident

open CFSG.CosetTable

theorem vCardLe : VCardLe := by
  obtain ⟨f2, c2⟩ := CertificateChecks.KernelMiscCoset.C3090.v2
  have : Finite (PG _ (restrictWords (subsetOf _ [0, 2, 3, 4, 5]) relsV1)) := f2
  obtain ⟨f1, c1⟩ := card_le_of_genSub_index relsV1 _ CertificateChecks.KernelMiscCoset.C3090.v1.1 CertificateChecks.KernelMiscCoset.C3090.v1.2
  have : Finite (PG _ (restrictWords (subsetOf 7 [0, 1, 2, 4, 5, 6]) relsV)) := f1
  obtain ⟨f0, c0⟩ := card_le_of_genSub_index relsV _ CertificateChecks.KernelMiscCoset.C3090.v0.1 CertificateChecks.KernelMiscCoset.C3090.v0.2
  refine ⟨f0, ?_⟩
  have := c0.trans <| Nat.mul_le_mul_left _ <| c1.trans <| Nat.mul_le_mul_left _ c2
  exact this.trans (by norm_num)

theorem mem_subsetOf_iff (i : Fin 7) : i ∈ subsetOf 7 [0, 1, 2, 4, 5, 6] ↔ i ≠ 3 := by
  revert i
  decide

theorem vwGenerated : VwGenerated := by
  obtain ⟨hfi, hidx⟩ := CertificateChecks.KernelMiscCoset.C3090.vw
  set S := subsetOf 7 [0, 1, 2, 4, 5, 6]
  have h1 : (genSub {r : FreeGroup (Fin 7) | r ∈ relsVw.map FreeGroup.mk} S).index = 1 :=
    Nat.le_antisymm hidx (Nat.pos_of_ne_zero hfi.index_ne_zero)
  rw [Subgroup.index_eq_one] at h1
  rw [VwGenerated, ← h1, genSub]
  congr 2
  ext i
  exact (mem_subsetOf_iff i).symm

end CFSG.EvenSmallLie.SympSix.Co3Ident
