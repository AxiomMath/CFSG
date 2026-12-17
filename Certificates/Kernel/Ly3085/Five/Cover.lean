
module

public import Certificates.Kernel.Ly3085.Five.CoverBase

public import Certificates.Kernel.Ly3085.Five.Glue
public import Certificates.Kernel.Ly3085.Five.Checks
public import Certificates.Kernel.LyFiveL1.Tree0
public import Certificates.Kernel.LyFiveL1.Tree1
public import Certificates.Kernel.LyFiveL1.Tree2
public import Certificates.Kernel.LyFiveL1.Tree3
public import Certificates.Kernel.LyFiveL1.Base
public import Certificates.Kernel.Ly3085.Squeeze
public import CFSG.Certificates.Kernel.Common.ForallChunks

public noncomputable section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.Ly.Omega CFSG.RankThree.Native
  CFSG.RankThree.PartOne.LyFive CFSG.KS.LyOm MulAction
open CFSG.KC.LyFive (wordF powF pow5F elF elW edgeF recF posF abL hL)
open CertificateChecks.KernelSporSch
open Matrix

set_option maxRecDepth 400000

section

variable (hseed : LySeed)
include hseed

theorem tr_mem {t : List ℤ} (ht : ∀ z ∈ t, z = 1 ∨ z = 2) {W : ℕ} {w : J hseed}
    (cW : LCanon 12 111 111 W) (eW : bigM W = mat hseed w) (h : CFSG.KD.LyFive.trOK t W = true) :
    (evalWord (seedFam hseed) t)⁻¹ * w * evalWord (seedFam hseed) t ∈ lyH hseed := by
  unfold CFSG.KD.LyFive.trOK at h
  rw [CFSG.KS.SporSch.HNXP.letB_eq'] at h
  obtain ⟨e1, e2⟩ := evalWord_eq hseed ht
  have lt1 : ∀ l ∈ t.map abL, l < 4 := fun l hl => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl
    exact abL_lt z
  have lt2 : ∀ l ∈ (t.reverse.map abL).map fun l => (l + 2) % 4, l < 4 := fun l hl => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hl
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨cT, eT⟩ := gab_word' hseed _ lt1
  obtain ⟨cTI, eTI⟩ := gab_word' hseed _ lt2
  rw [← e1] at eT
  rw [← e2] at eTI
  have m1 := fmul cTI cW
  have m2 := fmul m1.1 cT
  rw [m1.2, eTI, eW, eT, ← mat_mul hseed, ← mat_mul hseed] at m2
  set z := (evalWord (seedFam hseed) t)⁻¹ * w * evalWord (seedFam hseed) t
  have hE := el_eq
  have m3 := fmul m2.1 hE.1
  have m4 := fmul hE.1 m2.1
  have hc : mat hseed z * CFSG.Sporadic.LySchreier.lyE = CFSG.Sporadic.LySchreier.lyE * mat hseed z := by
    rw [← m2.2, ← hE.2, ← m3.2, ← m4.2, Nat.eq_of_beq_eq_true h]
  rw [← (F1 hseed).1, mem_stabilizer_iff]
  apply LyOperator.ext
  rw [LyOperator.smul_val hseed]
  change mat hseed z * CFSG.Sporadic.LySchreier.lyE * mat hseed z⁻¹ = CFSG.Sporadic.LySchreier.lyE
  rw [hc, Matrix.mul_assoc, ← mat_mul hseed, mul_inv_cancel, mat_one hseed, Matrix.mul_one]

theorem tr_x : (evalWord (seedFam hseed) xWord)⁻¹ * fiveX hseed * evalWord (seedFam hseed) xWord ∈ lyH hseed :=
  tr_mem hseed words_12.1 (x_facts hseed).1 (x_facts hseed).2 CFSG.KD.LyFive.trX

theorem tr_y3 : (evalWord (seedFam hseed) y3Word)⁻¹ * fiveY hseed * evalWord (seedFam hseed) y3Word ∈ lyH hseed :=
  tr_mem hseed words_12.2.1 (y_facts hseed).1 (y_facts hseed).2 CFSG.KD.LyFive.trY3

theorem tr_y1 : (evalWord (seedFam hseed) y1Word)⁻¹ * fiveY hseed * evalWord (seedFam hseed) y1Word ∈ lyH hseed :=
  tr_mem hseed words_12.2.2 (y_facts hseed).1 (y_facts hseed).2 CFSG.KD.LyFive.trY1

theorem fiveFacts_of : LyFiveFacts hseed := by
  refine ⟨tr_x hseed, tr_y3 hseed, tr_y1 hseed, conj_tA hseed, conj_tB hseed, fun n hn h1 h5 => ?_⟩
  by_cases hpos : posF CFSG.KD.LyFive.PB n = 16383
  · exact absurd h5 (not_pow5 hseed hn hpos h1)
  · obtain ⟨-, hq⟩ := CFSG.KS.LyFive.posOK_sound CFSG.KD.LyFive.pos n hn
    obtain ⟨hlt, ho⟩ := hq hpos
    have h := (tree_rel hseed _ hlt).2
    rw [ho] at h
    exact h

end

end CertificateChecks.KernelLy.Omega

end
