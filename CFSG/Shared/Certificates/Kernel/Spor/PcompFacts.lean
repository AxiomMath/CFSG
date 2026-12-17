module

public import Certificates.Data.Kernel.Spor.Chain
import CFSG.Certificates.Kernel.Spor.PK.Basic
import CFSG.Certificates.Kernel.Spor.PcompFacts

namespace CFSG.KC.EnumSound
open CFSG.KC.Enum
open CFSG.KS
variable {w : Nat}

public theorem wpt_eq_foldN (a b ai bi W : Nat) :
    ∀ len q, wpt w (mask w) a b ai bi W len q =
      foldN len (fun k q => CFSG.KC.Enum.lt w (mask w) a b ai bi (wl W k) q) q := by
  intro len
  induction len with
  | zero => intro q; rw [PK.foldN_eq]; rfl
  | succ k ih =>
    intro q
    have e : ∀ (f : Nat → Nat → Nat) (s : Nat), foldN (k + 1) f s = foldN k f (f k s) :=
      fun f s => by
        rw [PK.foldN_eq, PK.foldN_eq, List.range_succ, List.foldr_append, List.foldr_cons,
          List.foldr_nil]
    rw [e, ← ih]
    change strictN _ _ = _
    rw [PF.strictN_eqP]
    rfl

end CFSG.KC.EnumSound
