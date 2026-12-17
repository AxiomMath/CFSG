module

public import Certificates.Kernel.SchreierFam.J3Cq
public import Certificates.Kernel.Sporadic.J3K.Final
public import CFSG.Certificates.Kernel.Misc.ArrEnumOps
public import CFSG.Certificates.Kernel.HexaStabKGlue
public import CFSG.Certificates.Kernel.Spor.WordChunkSound
import CFSG.Init.Data.Array.Basic
import CFSG.Init.GetElem
import CFSG.Shared.Certificates.Kernel.HexaStabKGlue
import CFSG.Shared.Certificates.Kernel.SchreierFam.J3Cq

public section

namespace CertificateChecks.KernelSchreierFam.J3CqBind

open CFSG CFSG.ClassicalInvolution CFSG.ClassicalInvolution.J3Data CFSG.Monster.B.Co2.Native
  CFSG.Sporadic.J3.Native
open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.SchreierFam CFSG.KC.Misc.ArrEnum
  CFSG.KS.SporSch CertificateChecks.KernelSchreierFam.J3Cq CertificateChecks.KernelSpor.J3K

theorem hsz : szOK 20520 15 = true := by decide +kernel

theorem ab_bind : ∀ h < 2, abArr[h]! = unpack 20520 15 (AB h) := by
  intro h hh
  interval_cases h
  · have e : abArr[0]! = CFSG.Sporadic.SmallOddCore.Native.natArr (j3Data ()).tA := rfl
    have ea := Nat.eq_of_beq_eq_true a_pmk
    rw [e, tA_D]
    refine (natArr_ofFn fun x hx => (pt_spec hx).2.1).trans ?_
    rw [← ea]
    rfl
  · have e : abArr[1]! = CFSG.Sporadic.SmallOddCore.Native.natArr (j3Data ()).tB := rfl
    have eb := Nat.eq_of_beq_eq_true b_pmk
    rw [e, tB_D]
    refine (natArr_ofFn fun x hx => (pt_spec hx).2.2.1).trans ?_
    rw [← eb]
    rfl

theorem abInv_bind : ∀ h < 2, abInv[h]! = unpack 20520 15 (ABI h) := by
  intro h hh
  have e : abInv[h]! = invCand 20520 abArr[h]! := CFSG.arr_map_get! _ _ (by
    have hs : abArr.size = 2 := rfl
    omega)
  rw [e, ab_bind h hh, abi_eq h hh]
  exact CFSG.KC.BfsPin.invCand_unpack (ab_perm h hh)

theorem abi_perm : ∀ h < 2, permB 20520 15 (ABI h) = true := fun h hh => by
  rw [abi_eq h hh]
  exact KC.Wit3.permB_inv hsz (ab_perm h hh)

theorem kk_bind : ∀ h < 2, kStrong[h]! = unpack 20520 15 (KK h) := by
  intro h hh
  have e : kStrong[h]! = wordA 20520 abArr abInv kWordsAB[h]! :=
    CFSG.toArray_map_get _ _ (by rw [kWords_len]; exact hh)
  rw [e, kk_eq h hh]
  exact wordA_unpack hsz ab_bind abInv_bind ab_perm abi_perm
    (by interval_cases h <;> decide +kernel)

theorem kk_perm : ∀ h < 2, permB 20520 15 (KK h) = true := fun h hh => by
  rw [kk_eq h hh]
  exact permB_wordK hsz ab_perm abi_perm (by interval_cases h <;> decide +kernel)

theorem kInv_bind : ∀ h < 2, kInv[h]! = unpack 20520 15 (KKI h) := by
  intro h hh
  have e : kInv[h]! = invCand 20520 kStrong[h]! := CFSG.arr_map_get! _ _ (by rw [kStrong_size]; exact hh)
  rw [e, kk_bind h hh, kki_eq h hh]
  exact CFSG.KC.BfsPin.invCand_unpack (kk_perm h hh)

theorem kki_perm : ∀ h < 2, permB 20520 15 (KKI h) = true := fun h hh => by
  rw [kki_eq h hh]
  exact KC.Wit3.permB_inv hsz (kk_perm h hh)

theorem s_binds : Binds 20520 15 SY.S 4 3 SY.BP sStrong sBase := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun j hj => ?_, rfl, by decide +kernel⟩
  · unfold sStrong
    simp [sWords_len]
  have e : sStrong[j]! = wordA 20520 kStrong kInv sWordsK[j]! :=
    CFSG.toArray_map_get _ _ (by rw [sWords_len]; exact hj)
  rw [e, sy_eq j hj]
  exact wordA_unpack hsz kk_bind kInv_bind kk_perm kki_perm (by interval_cases j <;> decide +kernel)

end CertificateChecks.KernelSchreierFam.J3CqBind

end
