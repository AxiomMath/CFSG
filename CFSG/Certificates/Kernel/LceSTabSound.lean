module

public import Certificates.Data.Kernel.LceSTab
public import Mathlib.GroupTheory.Index
import CFSG.Certificates.Kernel.LceSP.Main

public section

namespace CFSG.Certificates.LCE

open CFSG.KC CFSG.KC.LceS

@[expose] def letV {G : Type*} [Group G] (gen : ℕ → G) (l : ℕ) : G :=
  if l = 255 then 1 else if l % 2 = 0 then gen (l / 2) else (gen (l / 2))⁻¹

@[expose] noncomputable def bval {G : Type*} [Group G] (gen : ℕ → G) (W n : ℕ) : G :=
  ((List.range n).map fun i => letV gen (wLet W i)).prod

theorem lceOk_sound {blk WT RT ST LVs : ℕ → ℕ}
    {INV INV8 L nC nCl mLV a m Hs nR nS nf : ℕ} {Cs CCs : List ℕ} {S0 S1 X0 X1 : ℕ}
    (h : lceOk blk WT RT ST LVs INV INV8 L nC nCl mLV a m Hs nR nS nf Cs CCs S0 S1 X0 X1 = true)
    {G : Type*} [Group G] (gen : ℕ → G)
    (hrels : ∀ r < nR, bval gen (wWord (RT r)) (wLen (RT r)) = 1) :
    (Subgroup.closure ((fun j => bval gen (wWord (ST j)) (wLen (ST j))) '' {j | j < nS})).relIndex
        (Subgroup.closure (gen '' {g | 2 * g < L})) ≠ 0 ∧
      (Subgroup.closure ((fun j => bval gen (wWord (ST j)) (wLen (ST j))) '' {j | j < nS})).relIndex
        (Subgroup.closure (gen '' {g | 2 * g < L})) ≤ a :=
  CFSG.Certificates.LceP.lceOk_sound' h gen hrels

end CFSG.Certificates.LCE

end

namespace CFSG.Certificates.HO
open CFSG.KC
open CFSG.Certificates.LCE

public theorem bval_zero {G : Type*} [Group G] (gen : ℕ → G) (W : ℕ) : bval gen W 0 = 1 := by
  simp [bval]

end CFSG.Certificates.HO

namespace CertificateChecks.KernelCo2
open CFSG.Certificates
open CFSG.Certificates.LCE

public theorem letV_map {G H : Type*} [Group G] [Group H] (φ : G →* H) (gen : ℕ → G) (c : ℕ) :
    φ (letV gen c) = letV (fun k => φ (gen k)) c := by
  unfold letV
  split_ifs <;> simp

end CertificateChecks.KernelCo2

namespace CertificateChecks.KernelFi22
open CFSG.KC
open CFSG.Certificates
open CFSG.Certificates.LCE

public theorem bval_snoc {G : Type*} [Group G] (gen : ℕ → G) (W k : ℕ) :
    bval gen W (k + 1) = bval gen W k * letV gen (wLet W k) := by
  simp [bval, List.range_succ]

end CertificateChecks.KernelFi22

namespace CFSG.Certificates.McLD
open CFSG.KC
open CFSG.Certificates.LCE
set_option exponentiation.threshold 700

public theorem bval_map {H K : Type*} [Group H] [Group K] (f : H →* K) (z : ℕ → H) (W n : ℕ) :
    f (bval z W n) = bval (fun i => f (z i)) W n := by
  unfold bval
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, letV]
  split_ifs <;> simp

end CFSG.Certificates.McLD

namespace CertificateChecks.KernelCo2
open CFSG.KC

public theorem wLet_eq (W i : ℕ) : wLet W i = W / 2 ^ (8 * i) % 256 := by
  change (W >>> (8 * i)) &&& (2 ^ 8 - 1) = _
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

end CertificateChecks.KernelCo2
