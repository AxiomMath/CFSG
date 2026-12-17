module

public import CFSG.Sporadic.HNOddCore.FiveA
public import CFSG.Sporadic.HNOddCore.OddA
public import Certificates.Certificate2085
public import Certificates.Certificate2097
public import Certificates.Certificate2100
public import Certificates.Certificate16041
import CFSG.Init.Data.List.BasicAux
import Certificates.Kernel.SporSch.HN.Pt2085
import Certificates.Kernel.SporSch.HN.Small2085
import CFSG.Shared.Certificates.Kernel.SporSch.HN.Pt2085

public noncomputable section

namespace CFSG.Sporadic.HNOddCore

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native CFSG.ONSchreier
open CFSG.ONSchreier.Native CFSG.Sporadic.HNOddCore.Native Equiv

theorem five_small_parts :
    natChainOK natStrongArr = true ∧ a6NatOK natStrongArr = true ∧
    iOrbitOK = true ∧ aOrbitsOK = true ∧ labelsOK natStrongArr = true ∧
    gammaOK orb7 orb42 = true ∧ fiberOK = true ∧ pairsOK = true := by
  have h := CertificateChecks.KernelSporSch.HNSmall2085.small
  unfold fiveSmallChecks fiveSmallChecksN at h
  rw [← natStrongArr_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem a6_parts :
    FAData.a6Words.size = 4 ∧ ∀ k < 4, plettersOK 17 FAData.a6Words[k]! = true ∧
    ∀ i < 6, ((natImgs natStrongArr FAData.a6Words)[k]!)[i]! = i := by
  have h := five_small_parts.2.1
  unfold a6NatOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun k hk => ?_⟩
  have := allBelowN_spec h.2 hk
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1, fun i hi => by simpa using allBelowN_spec this.2 hi⟩

theorem aWords_size :
    FAData.aWords.size = 5 := fa_nat_parts.2.2.2.2.1

theorem aWords_letters
    {j : ℕ} (hj : j < 5) : plettersOK 17 FAData.aWords[j]! = true :=
  (fa_nat_parts.2.2.2.2.2 j hj).1

theorem fJ_comm_commJ :
    fJ * commJ = commJ * fJ := by
  have ha := CertificateChecks.KernelSporSch.HNPt2085.fJ_comm_aGen (j := 0) (by norm_num)
  have hai : fJ * (aGenJ 0)⁻¹ = (aGenJ 0)⁻¹ * fJ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ha, ← mul_assoc, inv_mul_cancel, one_mul]
  have hgi : fJ * g5J⁻¹ = g5J⁻¹ * fJ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, CertificateChecks.KernelSporSch.HNPt2085.fJ_comm_g5, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [commJ, show FAData.iCommIdx = 0 from rfl]
  calc fJ * ((aGenJ 0)⁻¹ * g5J⁻¹ * aGenJ 0 * g5J)
      = (fJ * (aGenJ 0)⁻¹) * g5J⁻¹ * aGenJ 0 * g5J := by group
    _ = (aGenJ 0)⁻¹ * (fJ * g5J⁻¹) * aGenJ 0 * g5J := by rw [hai]; group
    _ = (aGenJ 0)⁻¹ * g5J⁻¹ * (fJ * aGenJ 0) * g5J := by rw [hgi]; group
    _ = (aGenJ 0)⁻¹ * g5J⁻¹ * aGenJ 0 * (fJ * g5J) := by rw [ha]; group
    _ = (aGenJ 0)⁻¹ * g5J⁻¹ * aGenJ 0 * g5J * fJ := by rw [CertificateChecks.KernelSporSch.HNPt2085.fJ_comm_g5]; group

theorem fJ_comm_iGen
    (k : ℕ) : fJ * iGen k = iGen k * fJ := by
  unfold iGen
  split_ifs with h
  · exact CertificateChecks.KernelSporSch.HNPt2085.fJ_comm_aGen h
  · exact fJ_comm_commJ

theorem fFixed_getElem! {k : ℕ} : FAData.fFixed.toArray[k]! = FAData.fFixed.getD k 0 :=
  arr_get _ k

theorem omList :
    PtList hnsData.n FAData.fFixed.toArray where
  lt k hk := by
    rw [fFixed_getElem!]
    exact fFixed_lt k (by simpa [fFixed_length] using hk)
  inj k hk l hl he := by
    rw [fFixed_getElem!, fFixed_getElem!] at he
    exact fFixed_inj k (by simpa [fFixed_length] using hk) l (by simpa [fFixed_length] using hl) he

theorem fFixed_size :
    FAData.fFixed.toArray.size = 50 := by simp [Certificates.certificate16041.2.2.2.2.2.2.2.2.1]

@[expose] def omPt
    (k : Fin 50) : X := omList.pt ⟨k, by rw [fFixed_size]; exact k.2⟩

theorem fix_fJ
    (x : X) : fJ • x = x ↔ ∃ k : Fin 50, omPt k = x := by
  rw [five_fix]
  constructor
  · intro hx
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hx
    have hi50 : i < 50 := by rw [← Certificates.certificate16041.2.2.2.2.2.2.2.2.1]; exact hi
    refine ⟨⟨i, hi50⟩, Fin.ext ?_⟩
    rw [omPt, PtList.pt_val]
    simp only [List.getElem!_toArray]
    rw [getElem!_pos _ i hi, hie]
  · rintro ⟨k, rfl⟩
    rw [omPt, PtList.pt_val]
    simp only [List.getElem!_toArray]
    rw [getElem!_pos _ (k : ℕ) (by rw [Certificates.certificate16041.2.2.2.2.2.2.2.2.1]; exact k.2)]
    exact List.getElem_mem _

end CFSG.Sporadic.HNOddCore
