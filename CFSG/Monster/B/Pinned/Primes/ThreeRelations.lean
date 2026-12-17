module

public import CFSG.Monster.B.Pinned.Primes.SixPrimes
public import Certificates.Certificate16008
import Certificates.Kernel.BabyMonster.Three.Facts
public import CFSG.Monster.B.Max2.Pinned
public import CFSG.Monster.B.Pinned.Primes.ThreeWords
public import Certificates.Certificate3103
public import Certificates.Data.CFSGNative.MonsterB.DyadicFile

public section

namespace CFSG.Monster.B.Pinned

open Bin Primes.Native CFSG.Blueprint

theorem orderOf_xThree :
    orderOf xThree = 40 := by
  obtain ⟨h40, h20, h8, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  exact orderOf_eq_of_exact (rs := [2, 5]) (by norm_num) h40 (by simpa using ⟨h20, h8⟩)
    (by decide)

theorem orderOf_hThree :
    orderOf hThree = 8 := by
  obtain ⟨-, -, -, h8, h4, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  exact orderOf_eq_of_exact (rs := [2]) (by norm_num) h8 (by simpa using h4) (by decide)

theorem orderOf_qThree
    (i : Fin 8) : orderOf (qThree i) = 3 := by
  obtain ⟨-, -, -, -, -, hq, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  exact orderOf_of_prime (by norm_num) (hq i)

theorem orderOf_zThree :
    orderOf zThree = 3 := by
  obtain ⟨-, -, -, -, -, -, hz3, hz1, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  exact orderOf_of_prime (by norm_num) ⟨hz3, hz1⟩

theorem comm_qThree_zThree
    (i : Fin 8) : qThree i * zThree = zThree * qThree i := by
  obtain ⟨-, -, -, -, -, -, -, -, hqz, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  exact hqz i

theorem bcomm_qThree
    (i j : Fin 8) :
    bcomm (qThree i) (qThree j) = zThree ^ (MThree i j).val := by
  obtain ⟨-, -, -, -, -, -, hz3, -, -, hc, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  exact bcomm_all hz3 (by exact Certificates.certificate16008.2.2.2.2.2.2.2.1)
    (by exact Certificates.certificate16008.2.2.2.2.2.2.2.2.1)
    (by exact Certificates.certificate16008.2.2.2.2.2.2.2.2.2.1) hc i j

theorem zThree_conj_x :
    xThree⁻¹ * zThree * xThree = zThree ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  rw [h, sq]

theorem zThree_conj_h :
    hThree⁻¹ * zThree * hThree = zThree ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  rw [h, sq]

theorem XThree_val (i j : Fin 8) :
    (XThree i j).val = (threeXRows.getD i []).getD j 0 :=
  rowsMat_val (by exact Certificates.certificate16008.2.2.2.2.2.2.2.2.2.2.1 i j)

theorem YThree_val (i j : Fin 8) :
    (YThree i j).val = (threeYRows.getD i []).getD j 0 :=
  rowsMat_val (by exact Certificates.certificate16008.2.2.2.2.2.2.2.2.2.2.2.1 i j)

theorem cThree_val (i : Fin 8) :
    (cThree i).val = threeCVec.getD i 0 := by
  rw [cThree, rowsVec, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by exact Certificates.certificate16008.2.2.2.2.2.2.2.2.2.2.2.2.1 i)]

theorem dThree_val (i : Fin 8) :
    (dThree i).val = threeDVec.getD i 0 := by
  rw [dThree, rowsVec, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by exact Certificates.certificate16008.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i)]

theorem conj_x_qThree
    (i : Fin 8) :
    xThree⁻¹ * qThree i * xThree =
      (List.ofFn fun j => qThree j ^ (XThree i j).val).prod * zThree ^ (cThree i).val := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := CertificateChecks.KernelBM.Three.fact3161
  rw [h i]
  simp only [XThree_val, cThree_val]

theorem conj_h_qThree
    (i : Fin 8) :
    hThree⁻¹ * qThree i * hThree =
      (List.ofFn fun j => qThree j ^ (YThree i j).val).prod * zThree ^ (dThree i).val := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := CertificateChecks.KernelBM.Three.fact3161
  rw [h i]
  simp only [YThree_val, dThree_val]

theorem isUnit_det_MThree : IsUnit MThree.det := by
  have h := congrArg Matrix.det CertificateChecks.Batch16008.MThree_mul_inv_14
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

theorem isUnit_MThree :
    IsUnit MThree := (Matrix.isUnit_iff_isUnit_det _).2 isUnit_det_MThree

theorem rank_MThree : MThree.rank = 8 := by
  rw [Matrix.rank_of_isUnit _ isUnit_MThree, Fintype.card_fin]

theorem pinned_B_three_primary_exact_relations :
    orderOf xThree = 40 ∧ orderOf hThree = 8 ∧ (∀ i, orderOf (qThree i) = 3) ∧
      orderOf zThree = 3 ∧ (∀ i, bcomm (qThree i) zThree = 1) ∧
      (∀ i j, bcomm (qThree i) (qThree j) = zThree ^ (MThree i j).val) ∧ MThree.rank = 8 ∧
      xThree⁻¹ * zThree * xThree = zThree ^ 2 ∧ hThree⁻¹ * zThree * hThree = zThree ^ 2 ∧
      (∀ i, xThree⁻¹ * qThree i * xThree =
        (List.ofFn fun j => qThree j ^ (XThree i j).val).prod * zThree ^ (cThree i).val) ∧
      ∀ i, hThree⁻¹ * qThree i * hThree =
        (List.ofFn fun j => qThree j ^ (YThree i j).val).prod * zThree ^ (dThree i).val :=
  ⟨orderOf_xThree, orderOf_hThree, orderOf_qThree, orderOf_zThree,
    fun i => bcomm_eq_one_iff.2 (comm_qThree_zThree i), bcomm_qThree, rank_MThree,
    zThree_conj_x, zThree_conj_h, conj_x_qThree, conj_h_qThree⟩

end CFSG.Monster.B.Pinned
