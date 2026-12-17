module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Certificates.Kernel.Spor.PcompFacts
import CFSG.Certificates.Kernel.Spor.RawOrbEval

namespace CFSG.KS.SporSch
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Co2.Native

public theorem unpack_pidn₀ {n w : Nat} (hn : n < 16777216) (hw : n + 1 < 2 ^ w) :
    unpack n w (pidn n w) = idA n := by
  apply Array.ext
  · simp [unpack, idA]
  · intro i h1 _
    have hi : i < n := by simpa [unpack] using h1
    simp only [idA, Array.getElem_ofFn]
    rw [← getElem!_pos (unpack n w (pidn n w)) i h1, unpack_getT hi]
    exact PF.pg_pidn hn hw hi

end CFSG.KS.SporSch

namespace CFSG.KC.L34W.OCS
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

public theorem pg_lt' (w p j : ℕ) : pg w (mask w) p j < 2 ^ w := by
  rw [CFSG.KS.Raw.Orb.pg_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

end CFSG.KC.L34W.OCS
