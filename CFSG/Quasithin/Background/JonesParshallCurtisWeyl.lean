module

public import Certificates.Certificate17026


public section

namespace CFSG.Quasithin.JonesParshall.Curtis

open Matrix

@[expose] def wordProd (l : List (Fin 4)) : G5 := l.foldr (fun s g => sE s * g) 1

theorem wordProd_cons (s : Fin 4) (l : List (Fin 4)) :
    wordProd (s :: l) = sE s * wordProd l := rfl

theorem wordProd_coe (l : List (Fin 4)) :
    (wordProd l : Matrix (Fin 5) (Fin 5) (ZMod 2)) = toMat (bword l) := by
  induction l with
  | nil => exact toMat_bone.symm
  | cons s l ih =>
    change sM s * (wordProd l : Matrix (Fin 5) (Fin 5) (ZMod 2)) = toMat (bmul (sB s) (bword l))
    rw [ih, toMat_bmul, CertificateChecks.Batch17026.sM_eq_toMat_0]

theorem wordProd_append (l l' : List (Fin 4)) :
    wordProd (l ++ l') = wordProd l * wordProd l' := by
  induction l with
  | nil => simp [wordProd]
  | cons s l ih => rw [List.cons_append, wordProd_cons, wordProd_cons, ih, mul_assoc]

theorem wordProd_reverse_mul
    (l : List (Fin 4)) : wordProd l.reverse * wordProd l = 1 := by
  induction l with
  | nil => simp [wordProd]
  | cons s l ih =>
    rw [List.reverse_cons, wordProd_append, wordProd_cons s l]
    have e : wordProd [s] = sE s := by simp [wordProd]
    rw [e, mul_assoc, ← mul_assoc (sE s), CertificateChecks.Batch17000.sE_mul_self_2, one_mul, ih]

theorem wordProd_inv
    (l : List (Fin 4)) : (wordProd l)⁻¹ = wordProd l.reverse :=
  (eq_inv_of_mul_eq_one_left (wordProd_reverse_mul l)).symm

@[expose] def wE (k : Fin 120) : G5 := wordProd (canW k)

theorem canW_zero : canW 0 = [] := rfl

theorem wE_zero : wE 0 = 1 := rfl

theorem wE_eq_cons
    {k : Fin 120} (hk : k ≠ 0) : wE k = sE (headS k) * wE (tailIdx k) := by
  rw [wE, wE, CertificateChecks.Batch17026.canW_cons_3 k hk, wordProd_cons]

theorem length_tailIdx {k : Fin 120} (hk : k ≠ 0) :
    (canW (tailIdx k)).length + 1 = (canW k).length := by
  rw [CertificateChecks.Batch17026.canW_cons_3 k hk, List.length_cons]

theorem sE_mul_wE
    (s : Fin 4) (k : Fin 120) : sE s * wE k = wE (mulTab s k) := by
  apply Subtype.ext
  change sM s * (wordProd (canW k) : Matrix (Fin 5) (Fin 5) (ZMod 2)) =
    (wordProd (canW (mulTab s k)) : Matrix (Fin 5) (Fin 5) (ZMod 2))
  rw [wordProd_coe, wordProd_coe, CertificateChecks.Batch17026.sM_eq_toMat_0, ← toMat_bmul, CertificateChecks.Batch17026.sE_mul_wE_bits_4]

theorem conj_coe (l : List (Fin 4)) (g : G5) :
    ((wordProd l.reverse * g * wordProd l : G5) : Matrix (Fin 5) (Fin 5) (ZMod 2)) =
      (wordProd l.reverse : Matrix (Fin 5) (Fin 5) (ZMod 2)) *
        (g : Matrix (Fin 5) (Fin 5) (ZMod 2)) * (wordProd l : Matrix (Fin 5) (Fin 5) (ZMod 2)) :=
  rfl

theorem wE_conj
    (k : Fin 120) (s : Fin 4) :
    (wE k)⁻¹ * xE s * wE k ∈ Ugrp ∨ (wE k)⁻¹ * yE s * wE k ∈ Ugrp := by
  rw [wE, wordProd_inv, mem_Ugrp, mem_Ugrp, conj_coe, conj_coe, wordProd_coe, wordProd_coe]
  change IsUpU (_ * xM s * _) ∨ IsUpU (_ * yM s * _)
  rw [CertificateChecks.Batch17026.xM_eq_toMat_1, CertificateChecks.Batch17026.yM_eq_toMat_2, ← toMat_bmul, ← toMat_bmul, ← toMat_bmul, ← toMat_bmul]
  exact CertificateChecks.Batch17026.wE_conj_bits_5 k s

theorem wE_tail_conj
    {k : Fin 120} (hk : k ≠ 0) :
    (wE (tailIdx k))⁻¹ * xE (headS k) * wE (tailIdx k) ∈ Ugrp := by
  rw [wE, wordProd_inv, mem_Ugrp, conj_coe, wordProd_coe, wordProd_coe]
  change IsUpU (_ * xM (headS k) * _)
  rw [CertificateChecks.Batch17026.xM_eq_toMat_1, ← toMat_bmul, ← toMat_bmul]
  exact CertificateChecks.Batch17026.wE_tail_conj_bits_6 k hk

end CFSG.Quasithin.JonesParshall.Curtis
