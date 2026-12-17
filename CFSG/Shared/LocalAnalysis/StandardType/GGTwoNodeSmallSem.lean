module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeSmallSem
public import Certificates.Data.CFSGNative.TwoNodeSmall.Verify
import CFSG.Mathlib.Combinatorics.Additive.FreimanHom
import CFSG.Mathlib.Data.List.Basic
import CFSG.Mathlib.Data.ZMod.Defs

namespace CFSG.TwoNodeSmall

public lemma pww_vec_sigmaApply (P : Pt) [Fact P.p.Prime] (cb : Vec × Vec) (v : Vec) :
    P.vec (P.sigmaApply cb v) = P.vec v - (P.dotv cb.2 v : ZMod P.p) • P.vec cb.1 := by
  have hp : 0 < P.p := (Fact.out (p := P.p.Prime)).pos
  funext i
  simp only [Pt.sigmaApply, Pt.vec, Pt.ent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [pww2_getD_range_map]
  rw [pww2_cast_sigma_coord P.p (v.getD i.val 0)
      (P.dotv cb.2 v * (cb.1.getD i.val 0 % P.p)) hp, Nat.cast_mul, ZMod.natCast_mod]

end CFSG.TwoNodeSmall

namespace CFSG.TwoNodeSmall

public lemma pff_dotv_cast (P : Pt) (f v : Vec) :
    ((P.dotv f v : ℕ) : ZMod P.p) = P.dot (P.vec f) (P.vec v) := by
  simp only [Pt.dotv]
  rw [ZMod.natCast_mod, pff_foldl_range_map]
  simp only [Pt.dot, Pt.vec, Nat.cast_mul]

end CFSG.TwoNodeSmall
