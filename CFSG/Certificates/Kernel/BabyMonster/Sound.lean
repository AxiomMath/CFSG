module

public import CFSG.Certificates.Kernel.BabyMonster.StripLib
public import CFSG.Certificates.Kernel.BSeed.Sound

public section

namespace CFSG.KC.BM

open CFSG.KC.YModel CFSG.KC.BSeed CFSG.KC.BM.SL

theorem stripMat_mul_of_allStrips {Ws : List (List Nat)} {A C : List Nat}
    (hW : ∀ W ∈ Ws, wfMat W = true) (hA : wfMat A = true) (h : AllStrips Ws A C) :
    (Ws.map stripMat).foldl (· * ·) (stripMat A) = stripMat C := by
  rw [allStrips_spec h, wfMat_eq] at *
  simp only [wfMat_eq] at hW
  exact stripMatG_foldl (by norm_num) hW (wf_bit hA).1

theorem stripMat_mul_eq_one {Ws : List (List Nat)} {A : List Nat}
    (hW : ∀ W ∈ Ws, wfMat W = true) (hA : wfMat A = true) (h : AllStrips Ws A idStrips) :
    (Ws.map stripMat).foldl (· * ·) (stripMat A) = 1 := by
  rw [stripMat_mul_of_allStrips hW hA h, stripMat_eq]
  exact stripMatG_id (by norm_num) idStrips_eq

theorem rowsMat_eq_stripMat {R : List (List Nat)} {S : List Nat} (h : AllBlocks R S 0)
    (hS : wfMat S = true) :
    rowsMat 4370 (fun i => lget (lgetL R (Nat.div i 64)) (Nat.mod i 64)) = stripMat S := by
  obtain ⟨hl, hb⟩ := allBlocks_spec h
  rw [wfMat_eq] at hS
  have hS69 := (wf_bit hS).1
  have hR : ∀ s < 69, (R.getD s []).length = rowsSn 4370 s ∧
      sob 279680 4370 (R.getD s []) 0 0 = S.getD s 0 := fun s hs => by
    have := blockOK_spec (hb s (by omega))
    rwa [Nat.zero_add] at this
  ext i j
  have := (rows_of_blocks (by norm_num) (by norm_num) hS hR i.isLt).2 j.val
  change bz ((lget (lgetL R (i.val / 64)) (i.val % 64)).testBit j.val) = stripMatG 4370 S i j
  rw [stripMatG_apply, lget_eq, lgetL_eq, this]

end CFSG.KC.BM

end

namespace CertificateChecks.KernelBM.Pair
open CFSG.KC.BM
set_option maxRecDepth 100000

public theorem brm1 {A W C : List Nat} (hW : wfMat W = true) (hA : wfMat A = true)
    (h : AllStrips [W] A C) : stripMat A * stripMat W = stripMat C := by
  have e := stripMat_mul_of_allStrips (Ws := [W]) (fun X hX => by
    rw [List.mem_singleton.1 hX]
    exact hW) hA h
  rwa [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at e

end CertificateChecks.KernelBM.Pair

namespace CertificateChecks.KernelBM.E35
open CFSG.KC.BM
open scoped Matrix

public theorem mulA {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

end CertificateChecks.KernelBM.E35

namespace CertificateChecks.KernelBM.E35
open CFSG.KC.BM
open scoped Matrix

public theorem oneA {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

end CertificateChecks.KernelBM.E35
