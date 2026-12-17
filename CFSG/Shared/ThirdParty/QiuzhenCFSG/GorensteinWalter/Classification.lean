module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.Dihedral.GorensteinWalter.PGL2SquareRange

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.GorensteinWalter
open Matrix

public theorem mem_range_toPGL_of_pow_eq_one' {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (g : PGL2 K) (hg : g ^ p = 1) :
    g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range :=
  CFSG.GorensteinWalter.pgl2_mem_psl2Range_of_pow_odd (hp.odd_of_ne_two hp2) hg

end CFSG.HardMathSupport.Timmesfeld.CrossChar
