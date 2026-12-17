module

public import CFSG.Certificates.Kernel.Co1F2Sound
public import CFSG.Sporadic.HS.SmallF2Spec
import CFSG.Certificates.Kernel.Co1BMulSound
import CFSG.Certificates.Kernel.SporSch.PairJ3FaithSound

namespace CFSG.KC.Local3K
open CFSG.KC.M1F2
open CFSG.Sporadic.SmallF2
open CFSG.KC.Co1F2 (unpackR bind_sound)
open CFSG.Sporadic.SmallF2.Native
open scoped Matrix

public theorem vec_vmF (d X v : Nat) :
    toVecD d (vmF d X v) = toVecD d v ᵥ* rowsMatrix d (unpackR d X) := by
  rw [← CFSG.KC.F2W.vecMulN_unpackR]
  exact toVecD_vecMulN d _ _

end CFSG.KC.Local3K

namespace CFSG.KC.F2AlgRank
open CFSG.KC.Co1F2
open CFSG.KC.M1F2
open CFSG.KC.F2W
open CFSG.Sporadic.SmallF2
open scoped Matrix

public theorem unpackR_mat_idF (d : Nat) : rowsMatrix d (unpackR d (idF d)) = 1 := by
  ext i j
  rw [rowsMatrix_apply, Matrix.one_apply]
  have h : rowF d (idF d) i.val = CFSG.KLie.CT.pw2 i.val :=
    rowF_orN d (f := CFSG.KLie.CT.pw2) (fun k hk => by
      rw [KS.SporSch.PF2.pw2_eq]
      exact Nat.pow_lt_pow_right (by norm_num) hk) i.isLt
  rw [rowF_eq, KS.SporSch.PF2.pw2_eq] at h
  have e : (unpackR d (idF d))[i.val]? = some (2 ^ i.val) := by
    simp [unpackR, i.isLt, h]
  rw [e, Option.getD_some, toVecD_apply, Nat.testBit_two_pow]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp [hij, hij']

end CFSG.KC.F2AlgRank
