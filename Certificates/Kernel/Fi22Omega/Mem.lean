module

public import Certificates.Kernel.Fi22Omega.Glue
public import Certificates.Kernel.Fi22Omega.Sift
public import Certificates.Kernel.Sporadic.Fi22.C2066

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelFi22Omega

open CFSG.KC.Fi22Omega CFSG.KC.Enum CFSG.KS CertificateChecks.KernelI242 CertificateChecks.KernelSpor
  CFSG.Monster.B.Fischer CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.HardMathSupport.Solomon.Coordinator CFSG.Certificates CFSG.Certificates.Native

theorem y_mem_P
    {r : Nat} (hr : r < 8) : i242y r ∈ fi22P := by
  obtain ⟨hc, hs⟩ := band_true (allN_spec ySift r hr)
  have hIn := Fi22C2066.fi22InP_of (PS := Y.S) (yArr_eq hr) hc hs
  exact (siftA_iff_mem_originalSubgroup fi22ChainArrays (by norm_num) fi22Order_check.1
    (i242_rep_y hr)).1 hIn

end CertificateChecks.KernelFi22Omega

end

namespace CertificateChecks.KernelFi22Omega
open Equiv
open CFSG.KC.Fi22Omega
open CFSG.KC.Enum
open CFSG.KC.I242
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.BfsPin
open CertificateChecks.KernelI242
open CertificateChecks.KernelSpor
open CFSG.Monster.B.Fischer
open CFSG.Monster.B.Co2
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.RankThree.Native
open CFSG.Certificates.SetOrbit
open scoped Pointwise
set_option maxRecDepth 400000

public theorem fiveQ_le_stab :
    fi22FiveQ ≤ MulAction.stabilizer (Perm (Fin 3510)) (ptSet 3510 fi22OmegaU0) := by
  rw [fi22FiveQ, Subgroup.closure_le]
  rintro _ ⟨k, hk, rfl⟩
  have hk2 : k < 2 := by
    have := hk
    rw [Set.mem_ofPred_eq, CFSG.HardMathSupport.Solomon.Coordinator.fi22FiveQGenArrs_size] at this
    exact this
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, u0_eq]
  refine smul_eq_of_maps fun x hx => ?_
  have hc := cpK_iff (band_true (allN_spec lets k hk2)).2
  have hv := validA_unpack hc.2.1
  have hm := mapsOK_sound (allN_spec qFix k hk2) x (mem_u0L hx) hx
  have hq : ((permOfArr 3510 fi22FiveQGenArrs[k]!) x : Nat) = pg 12 4095 (H.F k) x := by
    rw [fiveQGen_eq hk2, ← (rep_of_validA hv) x, unpack_get3510 x.2]
  rw [wordPt_one, ← hq] at hm
  exact hm

end CertificateChecks.KernelFi22Omega

namespace CertificateChecks.KernelFi22Omega
open Equiv
open CFSG.KC.Fi22Omega
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelI242
open CFSG.Monster.B.Fischer
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Certificates.SetOrbit
open scoped Pointwise
set_option maxRecDepth 400000

public theorem i242Y_le_stab :
    i242Y ≤ MulAction.stabilizer (Perm (Fin 3510)) (ptSet 3510 fi22OmegaU0) := by
  rw [i242Y_eq, Subgroup.closure_le]
  rintro _ ⟨r, hr, rfl⟩
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, u0_eq]
  refine smul_eq_of_maps fun x hx => ?_
  obtain ⟨k, hk, hO⟩ := mem_orb hx
  have hm := mapsOK_sound (allN_spec (allN_spec yFix r hr) k hk) x (mem_u0L hx) hO
  have hy : ((i242y r) x : Nat) = pg 12 4095 (Y.S r) x := by
    rw [← i242_rep_y hr x, yArr_eq hr, unpack_get3510 x.2]
  rw [wordPt_one, ← hy] at hm
  exact orb_sub hk hm

end CertificateChecks.KernelFi22Omega
