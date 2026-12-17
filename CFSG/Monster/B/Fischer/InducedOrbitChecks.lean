module

public import CFSG.Monster.B.Fischer.InducedChecks
public import CFSG.Monster.B.TwoA.Census.NatCert
public meta import CFSG.Monster.B.Fischer.InducedChecks
public meta import CFSG.Monster.B.TwoA.Census.NatCert
public import CFSG.Monster.B.Fischer.InducedOrbitChecksInputs
public import Certificates.Certificate3035
public import CFSG.Certificates.Kernel.Spor.RawOrbGrp
public import CFSG.Certificates.Kernel.Spor.RawSound

public section

namespace CFSG.Monster.B.Fischer

open CFSG.Monster.B.TwoA.Census

theorem indAB_eq : ∀ g < 2, indAB g = indM22Gen g := by
  intro g hg
  rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
  · simp only [indAB, ↓reduceIte, indA]
  · simp only [indAB, one_ne_zero, ↓reduceIte, indB]

theorem wCert_cover : ∀ u < 1024, u ∈ (wCert 0).pts.toList ∨ u ∈
    (wCert 1).pts.toList ∨
    u ∈ (wCert 3).pts.toList ∨ u ∈ (wCert 7).pts.toList := by
  intro u hu
  have h : u ∈ (wCert 0).pts.toList ++ (wCert 1).pts.toList ++ (wCert 3).pts.toList ++
      (wCert 7).pts.toList := by
    rw [← (List.mergeSort_perm _ (fun a b => decide (a ≤ b))).mem_iff, CertificateChecks.Batch3035.wCert_sorted_2]
    exact List.mem_range.2 hu
  simp only [List.mem_append] at h
  tauto

theorem zCert_cover : ∀ n < 2464, n ∈ (zCert 0).pts.toList ∨ n ∈
    (zCert 24).pts.toList ∨
    n ∈ (zCert 1).pts.toList := by
  intro n hn
  have h : n ∈ (zCert 0).pts.toList ++ (zCert 24).pts.toList ++ (zCert 1).pts.toList := by
    rw [← (List.mergeSort_perm _ (fun a b => decide (a ≤ b))).mem_iff, CertificateChecks.Batch3035.zCert_sorted_5]
    exact List.mem_range.2 hn
  simp only [List.mem_append] at h
  tauto

theorem sArrs_get : ∀ k < 4, sArrs[k]! = wordArr (sWord k) := by
  intro k hk
  rw [sArrs, getElem!_pos _ _ (by simp [hk])]
  simp

theorem s2Arrs_get : ∀ k < 3, s2Arrs[k]! = wordArr (s2Word k) := by
  intro k hk
  rw [s2Arrs, getElem!_pos _ _ (by simp [hk])]
  simp

theorem sWord_letters : ∀ k < 4, ∀ z ∈ sWord k, z = 1 ∨ z = 2 := by decide +kernel

theorem s2Word_letters : ∀ k < 3, ∀ z ∈ s2Word k, z = 1 ∨ z = 2 := by decide +kernel

end CFSG.Monster.B.Fischer
