module

public import CFSG.Certificates.Kernel.TwistDce.Words
public import Certificates.Data.Kernel.TwistDce2.Defs

namespace CFSG.Certificates.TwDce2.Rels
open CFSG.KC.TwDce2
open CFSG.KC.TwDce
open CFSG.Certificates.TwDce.Words
open CFSG.KC.YModel

public theorem evP_eq (F : ℕ → ℕ) (w x : ℕ) :
    CFSG.KC.TwDce2.evP F w x = (lst w).foldl (fun p c => fieldAt 11 (F c) p) x := by
  rw [TwDce.Words.lst_eq]
  exact evP_loop' F (wLen w) (wStr w) x

end CFSG.Certificates.TwDce2.Rels
