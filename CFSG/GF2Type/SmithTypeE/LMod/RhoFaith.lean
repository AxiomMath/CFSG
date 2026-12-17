module

public import CFSG.GF2Type.SmithTypeE.LMod.RhoT6
import CFSG.Init.GetElem
import Certificates.Kernel.SmithL6K.GlueT
public import Certificates.Data.SmithL6Faith

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.GF2Type.SmithTypeE.LMod

open CFSG.SmithL6
open CFSG.LargeExtraspecial.SMod20 (V eq_of_decode_eq)

theorem tvCols_injective {a b : ℕ} (ha : a < 1953)
    (hb : b < 1953) (h : tvCols a = tvCols b) : a = b := by
  have hchk := CertificateChecks.KernelSmithL6K.tvArrInj_holds
  simp only [chkTvArrInj, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hchk
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hchk b hb a hlt (by rw [CFSG.SmithL6.K.tvArr_get ha, CFSG.SmithL6.K.tvArr_get hb]; exact h)
  · exact hchk a ha b hlt (by rw [CFSG.SmithL6.K.tvArr_get ha, CFSG.SmithL6.K.tvArr_get hb]; exact h.symm)

section Faith

theorem tvEquiv_injective {a b : ℕ} (ha : a < 1953) (hb : b < 1953) (h : tvEquiv a = tvEquiv b) :
    a = b := by
  refine tvCols_injective ha hb
    (arr_ext! (by rw [CFSG.SmithL6.K.tvCols_size, CFSG.SmithL6.K.tvCols_size]) fun m hm => ?_)
  have hm20 : m < 20 := by rwa [CFSG.SmithL6.K.tvCols_size] at hm
  have h1 := congrArg (fun L : V ≃ₗ[ZMod 2] V => L (Pi.single ⟨m, hm20⟩ 1)) h
  simp only [tvEquiv_single ha, tvEquiv_single hb] at h1
  exact eq_of_decode_eq (tvInv_parts ha m hm20).1 (tvInv_parts hb m hm20).1 h1

end Faith

section Rho

theorem rhoMod_injective : Function.Injective (rhoMod : T6 →* (V ≃ₗ[ZMod 2] V)) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  refine Subtype.ext (Equiv.ext fun k => ?_)
  have h := rhoMod_conj_tvEquiv g k
  rw [hg, one_mul, inv_one, mul_one] at h
  exact (Fin.ext (tvEquiv_injective k.2 ((g : Equiv.Perm (Fin 1953)) k).2 h)).symm

end Rho

end CFSG.GF2Type.SmithTypeE.LMod
