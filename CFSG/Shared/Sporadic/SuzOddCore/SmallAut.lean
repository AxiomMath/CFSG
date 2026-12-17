module

public import CFSG.Sporadic.SmallOddCore.Assembly
public import CFSG.Sporadic.SuzOddCore.Perms
import CFSG.Sporadic.SuzOddCore.SmallAut

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance
open CFSG.Sporadic.SuzOddCore
open CFSG.Sporadic.SmallOddCore

public theorem suz_autModel :
    AutModel suzM suzT where
  le := suzM_le_suzT
  conj_mem := fun _ hx _ hp => suzT_conj_mem_suzM hx hp
  surj := fun α => by
    obtain ⟨t, rfl⟩ := suzConjT_bijective.2 α
    exact ⟨(t : Equiv.Perm (Fin 1782)), t.2, fun p => suzConjT_apply t p⟩
  inj := fun x _ hc => by
    have hxc : x ∈ Subgroup.centralizer (suzM : Set (Equiv.Perm (Fin 1782))) :=
      Subgroup.mem_centralizer_iff.2 fun p hp => (hc p hp).symm
    rw [suzM_centralizer, Subgroup.mem_bot] at hxc
    exact hxc

end CFSG.HardMathSupport.Dickson.LocalTwoBalance
