module

public import CFSG.ClassicalInvolution.SmallCases.NobqJ3Inputs
import Certificates.Kernel.SchreierFam.J3CqLv
import Certificates.Kernel.Sporadic.J3K.Final
import CFSG.Certificates.Kernel.SchreierFam.All3Sound
import CFSG.Certificates.Kernel.SchreierFam.CqKSound
import CFSG.Certificates.Kernel.Misc.ArrEnumOps
import CFSG.Certificates.Kernel.HexaStabKGlue
import CFSG.Certificates.Kernel.Spor.WordChunkSound
import CFSG.Certificates.Kernel.Spor.RawAgree
import CFSG.Init.Data.Array.Basic
import CFSG.Init.GetElem
import CFSG.Shared.Certificates.Kernel.HexaStabKGlue
import CFSG.Shared.Certificates.Kernel.SchreierFam.J3Cq

namespace CertificateChecks.Batch9303

open CFSG CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Nobq CFSG.ClassicalInvolution.J3Data
  CFSG.ClassicalInvolution.J3Proof CFSG.Monster.B.Co2.Native CFSG.Sporadic.J3.Native
  CFSG.Sporadic.RuSchreier
open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.SchreierFam CFSG.KC.Misc.ArrEnum
  CFSG.KS.SporSch CertificateChecks.KernelSchreierFam.J3Cq CertificateChecks.KernelSpor.J3K

theorem hsz : szOK 20520 15 = true := by decide +kernel

theorem ab_bind : ∀ h < 2, abArr[h]! = unpack 20520 15 (AB h) := by
  intro h hh
  interval_cases h
  · have e : abArr[0]! = CFSG.Sporadic.SmallOddCore.Native.natArr (j3Data ()).tA := rfl
    have ea := Nat.eq_of_beq_eq_true a_pmk
    rw [e, KernelSchreierFam.J3CqBind.tA_D]
    refine (KernelSchreierFam.J3CqBind.natArr_ofFn fun x hx => (pt_spec hx).2.1).trans ?_
    rw [← ea]
    rfl
  · have e : abArr[1]! = CFSG.Sporadic.SmallOddCore.Native.natArr (j3Data ()).tB := rfl
    have eb := Nat.eq_of_beq_eq_true b_pmk
    rw [e, KernelSchreierFam.J3CqBind.tB_D]
    refine (KernelSchreierFam.J3CqBind.natArr_ofFn fun x hx => (pt_spec hx).2.2.1).trans ?_
    rw [← eb]
    rfl

theorem abInv_bind : ∀ h < 2, abInv[h]! = unpack 20520 15 (ABI h) := by
  intro h hh
  have e : abInv[h]! = invCand 20520 abArr[h]! := CFSG.arr_map_get! _ _ (by
    have hs : abArr.size = 2 := rfl
    omega)
  rw [e, ab_bind h hh, KernelSchreierFam.J3CqBind.abi_eq h hh]
  exact CFSG.KC.BfsPin.invCand_unpack (KernelSchreierFam.J3CqBind.ab_perm h hh)

theorem abi_perm : ∀ h < 2, permB 20520 15 (ABI h) = true := fun h hh => by
  rw [KernelSchreierFam.J3CqBind.abi_eq h hh]
  exact KC.Wit3.permB_inv hsz (KernelSchreierFam.J3CqBind.ab_perm h hh)

theorem kk_bind : ∀ h < 2, kStrong[h]! = unpack 20520 15 (KK h) := by
  intro h hh
  have e : kStrong[h]! = wordA 20520 abArr abInv kWordsAB[h]! :=
    CFSG.toArray_map_get _ _ (by rw [KernelSchreierFam.J3CqBind.kWords_len]; exact hh)
  rw [e, KernelSchreierFam.J3CqBind.kk_eq h hh]
  exact wordA_unpack hsz ab_bind abInv_bind KernelSchreierFam.J3CqBind.ab_perm abi_perm
    (by interval_cases h <;> decide +kernel)

theorem kk_perm : ∀ h < 2, permB 20520 15 (KK h) = true := fun h hh => by
  rw [KernelSchreierFam.J3CqBind.kk_eq h hh]
  exact permB_wordK hsz KernelSchreierFam.J3CqBind.ab_perm abi_perm (by interval_cases h <;> decide +kernel)

theorem kInv_bind : ∀ h < 2, kInv[h]! = unpack 20520 15 (KKI h) := by
  intro h hh
  have e : kInv[h]! = invCand 20520 kStrong[h]! := CFSG.arr_map_get! _ _ (by rw [KernelSchreierFam.J3CqBind.kStrong_size]; exact hh)
  rw [e, kk_bind h hh, KernelSchreierFam.J3CqBind.kki_eq h hh]
  exact CFSG.KC.BfsPin.invCand_unpack (kk_perm h hh)

theorem kki_perm : ∀ h < 2, permB 20520 15 (KKI h) = true := fun h hh => by
  rw [KernelSchreierFam.J3CqBind.kki_eq h hh]
  exact KC.Wit3.permB_inv hsz (kk_perm h hh)

theorem s_binds : Binds 20520 15 SY.S 4 3 SY.BP sStrong sBase := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun j hj => ?_, rfl, by decide +kernel⟩
  · unfold sStrong
    simp [KernelSchreierFam.J3CqBind.sWords_len]
  have e : sStrong[j]! = wordA 20520 kStrong kInv sWordsK[j]! :=
    CFSG.toArray_map_get _ _ (by rw [KernelSchreierFam.J3CqBind.sWords_len]; exact hj)
  rw [e, KernelSchreierFam.J3CqBind.sy_eq j hj]
  exact wordA_unpack hsz kk_bind kInv_bind kk_perm kki_perm (by interval_cases j <;> decide +kernel)

theorem gens_bind : ∀ k < [kStrong[0]!, kStrong[1]!].length,
    [kStrong[0]!, kStrong[1]!][k]! = unpack 20520 15 (KK k) ∧
      CFSG.KC.BfsPin.PP 20520 15 (KK k) := by
  intro k hk
  have hk2 : k < 2 := by simpa using hk
  refine ⟨?_, PP_of_permOK' hsz (kk_perm k hk2)⟩
  rw [← kk_bind k hk2]
  interval_cases k <;> rfl

theorem words_ok : ∀ l ∈ cqWords, l.length ≤ 4 ∧
    ∀ i ∈ l, i < [kStrong[0]!, kStrong[1]!].length := by
  decide

theorem cqAllK :
    all3K 20520 15 (mask 15) (20520 * 15) SY.LR SY.TR (cqK 20520 15 A KK cqWords) = true := by
  unfold all3K
  have e := Nat.eq_of_beq_eq_true rc0
  rw [e]
  have hP : ∀ k < 128, permOK 20520 15 (mask 15) (20520 * 15)
      (trAt 20520 (20520 * 15) SY.LR SY.TR 0 k)
      (SY.TRI (Nat.add (roff 20520 (20520 * 15) (SY.LR 0)) k)) = true := fun k hk =>
    (CFSG.KS.Raw.Orb.levelK_facts (SY.hl 0 (by norm_num))).2.2.2.2.2 k (by rw [e]; exact hk)
  exact CFSG.KS.Raw.Orb.allN_iff.2 fun a ha => cqSAll hP a ha

theorem sylow_cqAll : all3 20520 sLevels (cqTestA 20520 abArr[0]! kWit) = true := by
  have hA : abArr[0]! = unpack 20520 15 A := ab_bind 0 (by norm_num)
  rw [hA]
  exact all3_of_K s_binds sy_perm SY.hl (by norm_num)
    (fun G hG hQ => cqK_sound hsz (PP_of_permOK' hsz a_perm).1 gens_bind words_ok hG hQ)
    cqAllK

end CertificateChecks.Batch9303

public section

namespace Certificates

open CertificateChecks

open CFSG CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Nobq in
open CFSG.Certificates CFSG.Certificates.Native CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.Sporadic.RuSchreier CFSG.Sporadic.Schreier.Co3.Native CFSG.ClassicalInvolution.J3Data
  CFSG.ComponentClassification.J2Cover CFSG.ClassicalInvolution.J3Proof in
theorem certificate9303 : all3 20520 sLevels (cqTestA 20520 abArr[0]! kWit) = true :=
  CertificateChecks.Batch9303.sylow_cqAll

end Certificates
